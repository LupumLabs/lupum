import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import MinervaOrder.FairClosure

/-!
# Temporal exchange: join dissemination over a graph sequence (S826 intake)

The question. The fair-closure layer proves the fixed-graph theorem: under
uniform join exchange over one reflexive influence graph, every seed agrees
exactly when the graph is strongly connected, within diameter many coverage
rounds. The deployed topology is a sequence: peers wire it, partitions and
heals change it between rounds, and an adversary orders the firings inside a
round. This module states the exact replacement.

The model. A finite station set `ι`, a join-semilattice `S`, a reflexive
influence graph per round, and a coverage word per round. Station `i`
firing under graph `G` replaces its value by the join over the stations `G`
lets it read, itself included. A schedule is a list of graph-word pairs.

Three relations, never conflated:

* `Edge G`, the one-hop influence relation of one graph;
* `wordRel G w`, the Boolean trace of one word: `u` reaches `v` exactly
  when the seed at `u` occurs in the final value at `v`;
* `Relation.ReflTransGen (Edge G)`, static reachability.

What the module owns:

* the algebra: a firing is the join map of a masked relation, a word is the
  join map of the product of its masked relations, and a schedule is the
  join map of the product of its word relations (`run_eq_joinMap`);
* the interval `Edge G ⊆ wordRel G w ⊆ ReflTransGen (Edge G)` for every
  coverage word (`edge_le_wordRel`, `wordRel_le_anc`);
* the robust relation: the one-hop product of the graphs is exactly the
  pairwise intersection of the schedule relations over all coverage words,
  by the suppression schedule (`product_iff_forall_schedules`);
* the exact agreement theorem: every seed agrees after `r` rounds for
  every coverage word exactly when the one-hop product of the `r` graphs
  is complete (`agree_iff_complete`), and the exact worst-case time is the
  first complete prefix (`agreeBy_iff_complete_prefix`, `exists_pair_missing`);
* the round bounds: per-round strong connectivity gives `n − 1`
  (`complete_of_stronglyConnected`), every sliding `B`-window union strongly
  connected gives `(n − 1) B` (`complete_of_window`), every tail union
  strongly connected gives eventual agreement from every start with no
  uniform bound (`tail_iff_eventually_complete`), and the star family
  attains the ceilings (`star_reach`, `identity_pad`);
* the in-round order: one canonical sweep of a masked graph is one firing
  (`stepWord_maskGraph`), and the order can accelerate by the station count;
* the meet dual by order duality (`meet_agree_iff_complete`).

Non-claims. No probability, no clock beyond coverage rounds, no failure
detector, no membership change, no protocol. The static union graph bounds
nothing (`union_no_bound`). The graph-only product is a lower bound on the
endpoint, not an order-independent formula (`path_forward_reverse`).
-/

namespace MinervaOrder.TemporalExchange

open MinervaOrder.FairClosure Relation

universe u

variable {ι : Type u}

/-! ## Graphs and relations -/

/-- A reflexive influence graph: station `v` reads `nbr v`, which contains `v`. -/
structure Graph (ι : Type u) where
  /-- The stations `v` reads. -/
  nbr : ι → Finset ι
  /-- A station reads itself. -/
  self : ∀ v, v ∈ nbr v

/-- A graph from a neighbourhood map, with the self-loop added. -/
def withSelf [DecidableEq ι] (f : ι → Finset ι) : Graph ι :=
  ⟨fun v => insert v (f v), fun v => Finset.mem_insert_self v _⟩

/-- A relation on stations. -/
abbrev Rel (ι : Type u) := ι → ι → Prop

/-- Every pair is related. -/
def Complete (R : Rel ι) : Prop := ∀ u v, R u v

/-- Every station is related to itself. -/
def Refl (R : Rel ι) : Prop := ∀ u, R u u

/-- Composition, first `R` then `T`: `(R ∘r T) u v` holds when some `z` has `R u z` and `T z v`. -/
local infixr:80 " ∘r " => Relation.Comp

/-- `v` reads `u` in `G`. -/
def Edge (G : Graph ι) : Rel ι := fun u v => u ∈ G.nbr v

theorem Edge.refl (G : Graph ι) : Refl (Edge G) := G.self

instance (G : Graph ι) [DecidableEq ι] (u v : ι) : Decidable (Edge G u v) :=
  inferInstanceAs (Decidable (u ∈ G.nbr v))

theorem edge_eq (G : Graph ι) : Edge G = FairClosure.Edge G.nbr := rfl

theorem comp_refl {R T : Rel ι} (hR : Refl R) (hT : Refl T) : Refl (R ∘r T) :=
  fun u => ⟨u, hR u, hT u⟩

theorem comp_mono {R R' T T' : Rel ι} (hR : ∀ u v, R u v → R' u v) (hT : ∀ u v, T u v → T' u v) :
    ∀ u v, (R ∘r T) u v → (R' ∘r T') u v :=
  fun _ _ ⟨z, h1, h2⟩ => ⟨z, hR _ _ h1, hT _ _ h2⟩

/-- Composition with a reflexive relation on the right only grows the relation. -/
theorem le_comp_right {R T : Rel ι} (hT : Refl T) {u v : ι} (h : R u v) : (R ∘r T) u v :=
  ⟨v, h, hT v⟩

theorem le_comp_left {R T : Rel ι} (hR : Refl R) {u v : ι} (h : T u v) : (R ∘r T) u v :=
  ⟨u, hR u, h⟩

/-- The one-hop temporal product of a graph sequence: `u` reaches `v` by taking at most one
edge per round, waiting on self-loops. -/
def product : List (Graph ι) → Rel ι
  | [] => Eq
  | G :: Gs => Edge G ∘r product Gs

@[simp] theorem product_nil : product ([] : List (Graph ι)) = Eq := rfl

@[simp] theorem product_cons (G : Graph ι) (Gs : List (Graph ι)) :
    product (G :: Gs) = Edge G ∘r product Gs := rfl

theorem product_refl (Gs : List (Graph ι)) : Refl (product Gs) := by
  induction Gs with
  | nil => exact fun u => rfl
  | cons G Gs ih => exact comp_refl G.self ih

theorem product_append (Gs Hs : List (Graph ι)) :
    product (Gs ++ Hs) = product Gs ∘r product Hs := by
  induction Gs with
  | nil => simp [eq_comp]
  | cons G Gs ih => simp [ih, comp_assoc]

/-- Prefix products only grow: the self-loops let a datum wait. -/
theorem product_le_append (Gs Hs : List (Graph ι)) {u v : ι} (h : product Gs u v) :
    product (Gs ++ Hs) u v := by
  rw [product_append]; exact le_comp_right (product_refl Hs) h

/-- One edge at round `j` is a temporal path: wait before, wait after. -/
theorem product_of_edge {Gs : List (Graph ι)} {j : ℕ} (hj : j < Gs.length) {u v : ι}
    (h : Edge Gs[j] u v) : product Gs u v := by
  induction Gs generalizing j with
  | nil => simp at hj
  | cons G Gs ih =>
    cases j with
    | zero => exact ⟨v, h, product_refl Gs v⟩
    | succ j => exact ⟨u, G.self u, ih (Nat.lt_of_succ_lt_succ hj) h⟩

/-- A temporal path is a path in the static union. -/
theorem product_le_union {Gs : List (Graph ι)} {u v : ι} (h : product Gs u v) :
    ReflTransGen (fun a b => ∃ G ∈ Gs, Edge G a b) u v := by
  induction Gs generalizing u with
  | nil => exact h ▸ ReflTransGen.refl
  | cons G Gs ih =>
    obtain ⟨z, h1, h2⟩ := h
    refine ReflTransGen.head ⟨G, List.mem_cons_self, h1⟩ ?_
    exact (ih h2).mono fun a b ⟨H, hH, he⟩ => ⟨H, List.mem_cons_of_mem G hH, he⟩

/-! ## Words as relations -/

/-- The relation of one firing of `i`: target `i` reads its neighbourhood, every other
station keeps its own value. -/
def masked (G : Graph ι) (i : ι) : Rel ι := fun u v => (v = i ∧ Edge G u i) ∨ (v ≠ i ∧ u = v)

theorem masked_refl (G : Graph ι) (i : ι) : Refl (masked G i) := by
  intro u
  by_cases h : u = i
  · exact Or.inl ⟨h, h ▸ G.self i⟩
  · exact Or.inr ⟨h, rfl⟩

theorem masked_le_edge (G : Graph ι) (i : ι) {u v : ι} (h : masked G i u v) : Edge G u v := by
  rcases h with ⟨rfl, h⟩ | ⟨_, rfl⟩
  · exact h
  · exact G.self u

/-- The Boolean trace of a word: `u` reaches `v` exactly when the seed at `u` occurs in the
final value at `v`. -/
def wordRel (G : Graph ι) : List ι → Rel ι
  | [] => Eq
  | i :: w => masked G i ∘r wordRel G w

@[simp] theorem wordRel_nil (G : Graph ι) : wordRel G [] = Eq := rfl

@[simp] theorem wordRel_cons (G : Graph ι) (i : ι) (w : List ι) :
    wordRel G (i :: w) = masked G i ∘r wordRel G w := rfl

theorem wordRel_refl (G : Graph ι) (w : List ι) : Refl (wordRel G w) := by
  induction w with
  | nil => exact fun u => rfl
  | cons i w ih => exact comp_refl (masked_refl G i) ih

theorem wordRel_append (G : Graph ι) (v w : List ι) :
    wordRel G (v ++ w) = wordRel G v ∘r wordRel G w := by
  induction v with
  | nil => simp [eq_comp]
  | cons i v ih => simp [ih, comp_assoc]

/-- The lower inclusion: a coverage word realizes every one-hop edge. -/
theorem edge_le_wordRel (G : Graph ι) {w : List ι} (hw : Covers w) {u v : ι} (h : Edge G u v) :
    wordRel G w u v := by
  have key : ∀ w : List ι, v ∈ w → wordRel G w u v := by
    intro w hv
    induction w with
    | nil => simp at hv
    | cons i w ih =>
      by_cases hi : i = v
      · subst hi; exact ⟨i, Or.inl ⟨rfl, h⟩, wordRel_refl G w i⟩
      · refine ⟨u, masked_refl G i u, ih ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd rfl hi
        · exact hv
  exact key w (hw v)

/-- The upper inclusion: a word never exceeds static reachability. -/
theorem wordRel_le_anc (G : Graph ι) (w : List ι) {u v : ι} (h : wordRel G w u v) :
    ReflTransGen (Edge G) u v := by
  induction w generalizing u with
  | nil => exact h ▸ ReflTransGen.refl
  | cons i w ih =>
    obtain ⟨z, h1, h2⟩ := h
    exact ReflTransGen.head (masked_le_edge G i h1) (ih h2)

/-! ## Schedules -/

/-- A schedule: one graph and one word per round. -/
abbrev Schedule (ι : Type u) := List (Graph ι × List ι)

/-- The graphs of a schedule. -/
def graphs (sched : Schedule ι) : List (Graph ι) := sched.map Prod.fst

/-- Every round of the schedule is a coverage word. -/
def Covering (sched : Schedule ι) : Prop := ∀ p ∈ sched, Covers p.2

/-- The Boolean trace of a schedule. -/
def schedRel : Schedule ι → Rel ι
  | [] => Eq
  | (G, w) :: rest => wordRel G w ∘r schedRel rest

@[simp] theorem schedRel_nil : schedRel ([] : Schedule ι) = Eq := rfl

@[simp] theorem schedRel_cons (G : Graph ι) (w : List ι) (rest : Schedule ι) :
    schedRel ((G, w) :: rest) = wordRel G w ∘r schedRel rest := rfl

theorem schedRel_refl (sched : Schedule ι) : Refl (schedRel sched) := by
  induction sched with
  | nil => exact fun u => rfl
  | cons p rest ih => obtain ⟨G, w⟩ := p; exact comp_refl (wordRel_refl G w) ih

/-- The robust product is below every covering schedule's trace. -/
theorem product_le_schedRel {sched : Schedule ι} (hcov : Covering sched) {u v : ι}
    (h : product (graphs sched) u v) : schedRel sched u v := by
  induction sched generalizing u with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨G, w⟩ := p
    obtain ⟨z, h1, h2⟩ := h
    exact ⟨z, edge_le_wordRel G (hcov (G, w) List.mem_cons_self) h1,
      ih (fun q hq => hcov q (List.mem_cons_of_mem _ hq)) h2⟩

/-- A schedule trace is a path in the static union of its graphs. -/
theorem schedRel_le_union {sched : Schedule ι} {u v : ι} (h : schedRel sched u v) :
    ReflTransGen (fun a b => ∃ G ∈ graphs sched, Edge G a b) u v := by
  induction sched generalizing u with
  | nil => exact h ▸ ReflTransGen.refl
  | cons p rest ih =>
    obtain ⟨G, w⟩ := p
    obtain ⟨z, h1, h2⟩ := h
    refine ReflTransGen.trans ((wordRel_le_anc G w h1).mono fun a b he =>
      ⟨G, List.mem_cons_self, he⟩) ?_
    exact (ih h2).mono fun a b ⟨H, hH, he⟩ => ⟨H, List.mem_cons_of_mem _ hH, he⟩

/-! ## Values: the join map of a relation -/

section Values

variable {S : Type*} [SemilatticeSup S] [DecidableEq ι] [Fintype ι]

/-- Firing station `i` under `G`: the join over the stations `i` reads. -/
def fire (G : Graph ι) (i : ι) (x : ι → S) : ι → S := joinUpdate G.nbr G.self i x

/-- Running a schedule: each round fires its word under its graph. -/
def run : Schedule ι → (ι → S) → ι → S
  | [], x => x
  | (G, w) :: rest, x => run rest (stepWord (fire G) w x)

omit [Fintype ι] in
@[simp] theorem run_nil (x : ι → S) : run [] x = x := rfl

omit [Fintype ι] in
@[simp] theorem run_cons (G : Graph ι) (w : List ι) (rest : Schedule ι) (x : ι → S) :
    run ((G, w) :: rest) x = run rest (stepWord (fire G) w x) := rfl

open Classical in
/-- The join map of a reflexive relation: station `v` takes the join of `x u` over the `u`
related to `v`. -/
noncomputable def joinMap (R : Rel ι) (hR : Refl R) (x : ι → S) : ι → S :=
  fun v => (Finset.univ.filter fun u => R u v).sup' ⟨v, by simp [hR v]⟩ x

omit [DecidableEq ι] in
theorem le_joinMap {R : Rel ι} (hR : Refl R) (x : ι → S) {u v : ι} (h : R u v) :
    x u ≤ joinMap R hR x v := by
  classical
  exact Finset.le_sup' x (by simp [h])

omit [DecidableEq ι] in
theorem joinMap_le {R : Rel ι} (hR : Refl R) (x : ι → S) {v : ι} {b : S}
    (h : ∀ u, R u v → x u ≤ b) : joinMap R hR x v ≤ b := by
  classical
  exact Finset.sup'_le _ _ fun u hu => h u (by simpa using hu)

omit [DecidableEq ι] in
theorem joinMap_congr {R T : Rel ι} (hR : Refl R) (hT : Refl T) (h : ∀ u v, R u v ↔ T u v)
    (x : ι → S) : joinMap R hR x = joinMap T hT x := by
  funext v
  exact le_antisymm (joinMap_le hR x fun u hu => le_joinMap hT x ((h u v).mp hu))
    (joinMap_le hT x fun u hu => le_joinMap hR x ((h u v).mpr hu))

omit [DecidableEq ι] in
/-- Join maps compose along relation composition: the first relation is applied first. -/
theorem joinMap_comp {R T : Rel ι} (hR : Refl R) (hT : Refl T) (x : ι → S) :
    joinMap T hT (joinMap R hR x) = joinMap (R ∘r T) (comp_refl hR hT) x := by
  funext v
  apply le_antisymm
  · refine joinMap_le hT _ fun z hz => joinMap_le hR x fun u hu => ?_
    exact le_joinMap (comp_refl hR hT) x ⟨z, hu, hz⟩
  · refine joinMap_le (comp_refl hR hT) x fun u ⟨z, hu, hz⟩ => ?_
    exact (le_joinMap hR x hu).trans (le_joinMap hT _ hz)

/-- One firing is the join map of its masked relation. -/
theorem fire_eq_joinMap (G : Graph ι) (i : ι) (x : ι → S) :
    fire G i x = joinMap (masked G i) (masked_refl G i) x := by
  funext v
  by_cases hv : v = i
  · subst hv
    unfold fire
    rw [joinUpdate_apply_self]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun u hu => le_joinMap (masked_refl G v) x (Or.inl ⟨rfl, hu⟩)
    · refine joinMap_le (masked_refl G v) x fun u hu => ?_
      rcases hu with ⟨_, hu⟩ | ⟨hne, _⟩
      · exact Finset.le_sup' x hu
      · exact absurd rfl hne
  · unfold fire
    rw [joinUpdate_apply_ne G.nbr G.self hv]
    apply le_antisymm
    · exact le_joinMap (masked_refl G i) x (Or.inr ⟨hv, rfl⟩)
    · refine joinMap_le (masked_refl G i) x fun u hu => ?_
      rcases hu with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h hv
      · exact le_rfl

/-- One round is the join map of its word relation. -/
theorem stepWord_eq_joinMap (G : Graph ι) (w : List ι) (x : ι → S) :
    stepWord (fire G) w x = joinMap (wordRel G w) (wordRel_refl G w) x := by
  induction w generalizing x with
  | nil =>
    funext v
    exact le_antisymm (le_joinMap (wordRel_refl G []) x rfl)
      (joinMap_le (wordRel_refl G []) x fun u hu => hu ▸ le_rfl)
  | cons i w ih =>
    rw [stepWord_cons, ih, fire_eq_joinMap, joinMap_comp]
    rfl

/-- The exact endpoint: a schedule is the join map of its trace, connected or not. -/
theorem run_eq_joinMap (sched : Schedule ι) (x : ι → S) :
    run sched x = joinMap (schedRel sched) (schedRel_refl sched) x := by
  induction sched generalizing x with
  | nil =>
    funext v
    exact le_antisymm (le_joinMap (schedRel_refl []) x rfl)
      (joinMap_le (schedRel_refl []) x fun u hu => hu ▸ le_rfl)
  | cons p rest ih =>
    obtain ⟨G, w⟩ := p
    rw [run_cons, ih, stepWord_eq_joinMap, joinMap_comp]
    rfl

/-- The graph-only product is a lower bound on every endpoint. -/
theorem product_le_run {sched : Schedule ι} (hcov : Covering sched) (x : ι → S) {u v : ι}
    (h : product (graphs sched) u v) : x u ≤ run sched x v := by
  rw [run_eq_joinMap]
  exact le_joinMap (schedRel_refl sched) x (product_le_schedRel hcov h)

/-- No coordinate exceeds the global join. -/
theorem run_le_global [Nonempty ι] (sched : Schedule ι) (x : ι → S) (v : ι) :
    run sched x v ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  rw [run_eq_joinMap]
  exact joinMap_le (schedRel_refl sched) x fun u _ => Finset.le_sup' x (Finset.mem_univ u)

end Values

/-! ## The suppression schedule

For a high set `A`, fire every station outside the image of `A` first, then every station
inside it. The high set after the round is exactly the image. Iterated, the schedule keeps
the high set at the graph-only product, which makes the product exact pair by pair.
-/

section Suppression

variable [DecidableEq ι] [Fintype ι]

/-- The stations that read some station of `A`. -/
def image (G : Graph ι) (A : Finset ι) : Finset ι :=
  Finset.univ.filter fun v => ∃ a ∈ A, Edge G a v

theorem mem_image {G : Graph ι} {A : Finset ι} {v : ι} : v ∈ image G A ↔ ∃ a ∈ A, Edge G a v := by
  simp [image]

theorem subset_image (G : Graph ι) (A : Finset ι) : A ⊆ image G A :=
  fun a ha => mem_image.mpr ⟨a, ha, G.self a⟩

/-- Fire outside the image first, then inside. -/
noncomputable def suppressWord (G : Graph ι) (A : Finset ι) : List ι :=
  (Finset.univ \ image G A).toList ++ (image G A).toList

theorem suppressWord_covers (G : Graph ι) (A : Finset ι) : Covers (suppressWord G A) := by
  intro v
  unfold suppressWord
  rw [List.mem_append, Finset.mem_toList, Finset.mem_toList]
  by_cases h : v ∈ image G A
  · exact Or.inr h
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)

/-- While only stations outside the image fire, nothing leaves `A`. -/
theorem wordRel_outside {G : Graph ι} {A : Finset ι} {w : List ι}
    (hw : ∀ i ∈ w, i ∉ image G A) {a z : ι} (ha : a ∈ A) (h : wordRel G w a z) : z ∈ A := by
  induction w generalizing a with
  | nil => exact h ▸ ha
  | cons i w ih =>
    obtain ⟨y, hy, hz⟩ := h
    refine ih (fun j hj => hw j (List.mem_cons_of_mem i hj)) ?_ hz
    rcases hy with ⟨rfl, he⟩ | ⟨_, rfl⟩
    · exact absurd (mem_image.mpr ⟨a, ha, he⟩) (hw y List.mem_cons_self)
    · exact ha

omit [DecidableEq ι] [Fintype ι] in
/-- While only stations inside `B` fire, nothing leaves `B`. -/
theorem wordRel_inside {G : Graph ι} {B : Finset ι} {w : List ι} (hw : ∀ i ∈ w, i ∈ B)
    {a z : ι} (ha : a ∈ B) (h : wordRel G w a z) : z ∈ B := by
  induction w generalizing a with
  | nil => exact h ▸ ha
  | cons i w ih =>
    obtain ⟨y, hy, hz⟩ := h
    refine ih (fun j hj => hw j (List.mem_cons_of_mem i hj)) ?_ hz
    rcases hy with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hw y List.mem_cons_self
    · exact ha

/-- The suppression word keeps the high set inside the image. -/
theorem wordRel_suppress {G : Graph ι} {A : Finset ι} {a z : ι} (ha : a ∈ A)
    (h : wordRel G (suppressWord G A) a z) : z ∈ image G A := by
  unfold suppressWord at h
  rw [wordRel_append] at h
  obtain ⟨y, hy, hz⟩ := h
  have hyA : y ∈ A :=
    wordRel_outside (fun i hi => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).2) ha hy
  exact wordRel_inside (fun i hi => Finset.mem_toList.mp hi) (subset_image G A hyA) hz

/-- The image of `A` under the whole sequence: the graph-only reach set. -/
def iterImage : List (Graph ι) → Finset ι → Finset ι
  | [], A => A
  | G :: Gs, A => iterImage Gs (image G A)

@[simp] theorem iterImage_nil (A : Finset ι) : iterImage [] A = A := rfl

@[simp] theorem iterImage_cons (G : Graph ι) (Gs : List (Graph ι)) (A : Finset ι) :
    iterImage (G :: Gs) A = iterImage Gs (image G A) := rfl

theorem iterImage_append (Gs Hs : List (Graph ι)) (A : Finset ι) :
    iterImage (Gs ++ Hs) A = iterImage Hs (iterImage Gs A) := by
  induction Gs generalizing A with
  | nil => rfl
  | cons G Gs ih => simp [ih]

/-- The reach set is exactly the product's image. -/
theorem mem_iterImage {Gs : List (Graph ι)} {A : Finset ι} {z : ι} :
    z ∈ iterImage Gs A ↔ ∃ a ∈ A, product Gs a z := by
  induction Gs generalizing A with
  | nil => simp
  | cons G Gs ih =>
    rw [iterImage_cons, ih]
    constructor
    · rintro ⟨b, hb, hbz⟩
      obtain ⟨a, ha, hab⟩ := mem_image.mp hb
      exact ⟨a, ha, b, hab, hbz⟩
    · rintro ⟨a, ha, b, hab, hbz⟩
      exact ⟨b, mem_image.mpr ⟨a, ha, hab⟩, hbz⟩

theorem subset_iterImage (Gs : List (Graph ι)) (A : Finset ι) : A ⊆ iterImage Gs A :=
  fun a ha => mem_iterImage.mpr ⟨a, ha, product_refl Gs a⟩

theorem iterImage_mono (Gs : List (Graph ι)) {A B : Finset ι} (h : A ⊆ B) :
    iterImage Gs A ⊆ iterImage Gs B := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := mem_iterImage.mp hz
  exact mem_iterImage.mpr ⟨a, h ha, haz⟩

/-- The suppression schedule for a graph sequence from a high set. -/
noncomputable def suppress : List (Graph ι) → Finset ι → Schedule ι
  | [], _ => []
  | G :: Gs, A => (G, suppressWord G A) :: suppress Gs (image G A)

theorem graphs_suppress (Gs : List (Graph ι)) (A : Finset ι) : graphs (suppress Gs A) = Gs := by
  induction Gs generalizing A with
  | nil => rfl
  | cons G Gs ih => simp only [suppress, graphs, List.map_cons]; rw [← graphs, ih]

theorem covering_suppress (Gs : List (Graph ι)) (A : Finset ι) : Covering (suppress Gs A) := by
  induction Gs generalizing A with
  | nil => intro p hp; simp [suppress] at hp
  | cons G Gs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact suppressWord_covers G A
    · exact ih _ p hp

/-- Under the suppression schedule, the high set never exceeds the graph-only reach set. -/
theorem schedRel_suppress {Gs : List (Graph ι)} {A : Finset ι} {a z : ι} (ha : a ∈ A)
    (h : schedRel (suppress Gs A) a z) : z ∈ iterImage Gs A := by
  induction Gs generalizing A a with
  | nil => exact h ▸ ha
  | cons G Gs ih =>
    obtain ⟨y, hy, hz⟩ := h
    exact ih (wordRel_suppress ha hy) hz

/-- The robust relation is exactly the pairwise intersection of all covering schedule traces. -/
theorem product_iff_forall_schedules (Gs : List (Graph ι)) (u v : ι) :
    product Gs u v ↔
      ∀ sched : Schedule ι, graphs sched = Gs → Covering sched → schedRel sched u v := by
  constructor
  · intro h sched hg hcov
    exact product_le_schedRel hcov (hg ▸ h)
  · intro h
    have := h (suppress Gs {u}) (graphs_suppress Gs {u}) (covering_suppress Gs {u})
    obtain ⟨a, ha, hav⟩ := mem_iterImage.mp (schedRel_suppress (Finset.mem_singleton_self u) this)
    rwa [Finset.mem_singleton.mp ha] at hav

end Suppression

/-! ## The exact agreement theorem -/

section Agreement

variable {S : Type*} [SemilatticeSup S] [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- Every seed agrees at the global join after the schedule. -/
def Agrees (sched : Schedule ι) (x : ι → S) : Prop :=
  run sched x = fun _ => Finset.univ.sup' Finset.univ_nonempty x

/-- The strict-pair seed: `c` at `u`, `b` elsewhere. -/
def pairSeed (u : ι) (b c : S) : ι → S := fun k => if k = u then c else b

theorem global_pairSeed {b c : S} (hbc : b < c) (u : ι) :
    Finset.univ.sup' Finset.univ_nonempty (pairSeed u b c) = c := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ => ?_
    unfold pairSeed
    split_ifs
    · exact le_rfl
    · exact hbc.le
  · have := Finset.le_sup' (pairSeed u b c) (Finset.mem_univ u)
    simpa [pairSeed] using this

omit [Nonempty ι] in
/-- Under a schedule that keeps `u` away from `v`, the strict-pair seed stays low at `v`. -/
theorem run_pairSeed_eq_low {sched : Schedule ι} {u v : ι} (hmiss : ¬schedRel sched u v)
    (b c : S) : run sched (pairSeed u b c) v = b := by
  rw [run_eq_joinMap]
  apply le_antisymm
  · refine joinMap_le (schedRel_refl sched) _ fun w hw => ?_
    have : w ≠ u := fun h => hmiss (h ▸ hw)
    simp [pairSeed, this]
  · have hvu : v ≠ u := fun h => hmiss (h ▸ schedRel_refl sched v)
    have := le_joinMap (schedRel_refl sched) (pairSeed u b c) (schedRel_refl sched v)
    simpa [pairSeed, hvu] using this

/-- Every seed agrees after every covering schedule over `Gs` exactly when the one-hop product
of `Gs` is complete. The carrier must have a strict pair. -/
theorem agree_iff_complete (Gs : List (Graph ι)) (hnt : ∃ b c : S, b < c) :
    (∀ (x : ι → S) (sched : Schedule ι), graphs sched = Gs → Covering sched → Agrees sched x) ↔
      Complete (product Gs) := by
  constructor
  · intro h u v
    by_contra hmiss
    obtain ⟨b, c, hbc⟩ := hnt
    have hsched := h (pairSeed u b c) (suppress Gs {u}) (graphs_suppress Gs {u})
      (covering_suppress Gs {u})
    have hv : run (suppress Gs {u}) (pairSeed u b c) v = b := by
      refine run_pairSeed_eq_low ?_ b c
      intro hr
      obtain ⟨a, ha, hav⟩ :=
        mem_iterImage.mp (schedRel_suppress (Finset.mem_singleton_self u) hr)
      exact hmiss ((Finset.mem_singleton.mp ha) ▸ hav)
    have := congrFun hsched v
    rw [hv, global_pairSeed hbc] at this
    exact hbc.ne this
  · intro hc x sched hg hcov
    funext v
    apply le_antisymm (run_le_global sched x v)
    refine Finset.sup'_le _ _ fun u _ => ?_
    exact product_le_run hcov x (hg ▸ hc u v)

end Agreement

/-! ## Time: the first complete prefix

The sequence is infinite; the prefix of length `t` is the first `t` rounds. Prefix products
grow, so the exact worst-case time is the least `t` whose prefix product is complete. When
no prefix is complete, one pair is missing forever and the suppression schedules keep it
apart at every prefix.
-/

section Time

variable [DecidableEq ι] [Fintype ι]

/-- The rounds `k, k + 1, …, k + h - 1` of an infinite sequence. -/
def segment (G : ℕ → Graph ι) (k h : ℕ) : List (Graph ι) := (List.range h).map fun j => G (k + j)

/-- The first `t` rounds. -/
abbrev prefixList (G : ℕ → Graph ι) (t : ℕ) : List (Graph ι) := segment G 0 t

/-- The one-hop product of the first `t` rounds. -/
abbrev prefixProduct (G : ℕ → Graph ι) (t : ℕ) : Rel ι := product (prefixList G t)

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem segment_zero (G : ℕ → Graph ι) (k : ℕ) : segment G k 0 = [] := rfl

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem segment_length (G : ℕ → Graph ι) (k h : ℕ) : (segment G k h).length = h := by
  simp [segment]

omit [DecidableEq ι] [Fintype ι] in
theorem segment_add (G : ℕ → Graph ι) (k a b : ℕ) :
    segment G k (a + b) = segment G k a ++ segment G (k + a) b := by
  simp [segment, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem segment_succ (G : ℕ → Graph ι) (k h : ℕ) :
    segment G k (h + 1) = segment G k h ++ [G (k + h)] := by
  rw [segment_add]; rfl

omit [DecidableEq ι] [Fintype ι] in
theorem mem_segment {G : ℕ → Graph ι} {k h : ℕ} {H : Graph ι} :
    H ∈ segment G k h ↔ ∃ j < h, G (k + j) = H := by
  simp [segment]

omit [DecidableEq ι] [Fintype ι] in
theorem prefixProduct_mono (G : ℕ → Graph ι) {t t' : ℕ} (h : t ≤ t') {u v : ι}
    (huv : prefixProduct G t u v) : prefixProduct G t' u v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefixProduct, prefixList, segment_add]
  exact product_le_append _ _ huv

omit [DecidableEq ι] [Fintype ι] in
theorem complete_prefix_mono (G : ℕ → Graph ι) {t t' : ℕ} (h : t ≤ t')
    (hc : Complete (prefixProduct G t)) : Complete (prefixProduct G t') :=
  fun u v => prefixProduct_mono G h (hc u v)

omit [DecidableEq ι] in
/-- If no prefix is complete, one pair is missing at every prefix. -/
theorem exists_pair_missing (G : ℕ → Graph ι) (h : ∀ t, ¬Complete (prefixProduct G t)) :
    ∃ u v, ∀ t, ¬prefixProduct G t u v := by
  by_contra hall
  simp only [not_exists, not_forall, not_not] at hall
  choose t ht using fun p : ι × ι => hall p.1 p.2
  refine h (Finset.univ.sup t) fun u v => ?_
  exact prefixProduct_mono G (Finset.le_sup (Finset.mem_univ (u, v))) (ht (u, v))

theorem suppress_append (Gs : List (Graph ι)) (H : Graph ι) (A : Finset ι) :
    suppress (Gs ++ [H]) A = suppress Gs A ++ [(H, suppressWord H (iterImage Gs A))] := by
  induction Gs generalizing A with
  | nil => rfl
  | cons G Gs ih => simp [suppress, ih]

/-- The adversarial schedule for the first `t` rounds from seed station `u`; prefixes agree. -/
noncomputable def suppressPrefix (G : ℕ → Graph ι) (u : ι) (t : ℕ) : Schedule ι :=
  suppress (prefixList G t) {u}

theorem suppressPrefix_succ (G : ℕ → Graph ι) (u : ι) (t : ℕ) :
    suppressPrefix G u (t + 1) =
      suppressPrefix G u t ++ [(G t, suppressWord (G t) (iterImage (prefixList G t) {u}))] := by
  unfold suppressPrefix
  rw [prefixList, segment_succ, suppress_append, Nat.zero_add]

/-- A pair missing at every prefix is kept apart at every prefix by one prefix-consistent
family of covering schedules; the strict-pair seed never agrees. -/
theorem never_agrees {S : Type*} [SemilatticeSup S] [Nonempty ι] (G : ℕ → Graph ι) {u v : ι}
    (hmiss : ∀ t, ¬prefixProduct G t u v) (b c : S) :
    ∀ t, graphs (suppressPrefix G u t) = prefixList G t ∧ Covering (suppressPrefix G u t) ∧
      run (suppressPrefix G u t) (pairSeed u b c) v = b := by
  intro t
  refine ⟨graphs_suppress _ _, covering_suppress _ _, run_pairSeed_eq_low ?_ b c⟩
  intro hr
  obtain ⟨a, ha, hav⟩ := mem_iterImage.mp (schedRel_suppress (Finset.mem_singleton_self u) hr)
  exact hmiss t ((Finset.mem_singleton.mp ha) ▸ hav)

/-- Agreement by round `t` for every seed and every covering schedule is exactly completeness
of the prefix product; the worst-case time is the least such `t`. -/
theorem agreeBy_iff_complete_prefix {S : Type*} [SemilatticeSup S] [Nonempty ι]
    (G : ℕ → Graph ι) (t : ℕ) (hnt : ∃ b c : S, b < c) :
    (∀ (x : ι → S) (sched : Schedule ι), graphs sched = prefixList G t → Covering sched →
      Agrees sched x) ↔ Complete (prefixProduct G t) :=
  agree_iff_complete (prefixList G t) hnt

end Time

/-! ## Round bounds under connectivity disciplines

One growth lemma drives every bound: when the static union of a block of rounds is strongly
connected, the reach set of a nonempty proper set grows by at least one station across the
block. Per-round strong connectivity is the block of length one.
-/

/-- A path from inside `A` to outside `A` crosses the boundary. -/
theorem crossing_of_path {E : Rel ι} {A : Finset ι} :
    ∀ {a b : ι}, a ∈ A → b ∉ A → ReflTransGen E a b → ∃ x ∈ A, ∃ y, y ∉ A ∧ E x y := by
  intro a b ha hb h
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ he ih =>
    by_cases hc : c ∈ A
    · exact ⟨c, hc, d, hb, he⟩
    · exact ih hc

section Bounds

variable [DecidableEq ι] [Fintype ι]

/-- A proper finite set omits an element. -/
theorem exists_notMem_of_ne_univ {T : Finset ι} (h : T ≠ Finset.univ) : ∃ b, b ∉ T := by
  by_contra hall
  exact h (Finset.eq_univ_of_forall fun b => not_not.mp (not_exists.mp hall b))

/-- Extensive growing steps add one element per step until the set is full. -/
theorem card_foldl_ge {steps : List (Finset ι → Finset ι)}
    (hext : ∀ f ∈ steps, ∀ A, A ⊆ f A)
    (hgrow : ∀ f ∈ steps, ∀ A, A.Nonempty → A ≠ Finset.univ →
      ∃ y, y ∉ A ∧ y ∈ f A) {A : Finset ι} (hne : A.Nonempty) :
    min (Fintype.card ι) (A.card + steps.length) ≤
      (steps.foldl (fun T f => f T) A).card := by
  induction steps generalizing A with
  | nil => simp
  | cons f steps ih =>
      simp only [List.length_cons, List.foldl_cons]
      have hfext : A ⊆ f A := hext f List.mem_cons_self A
      have hstep : min (Fintype.card ι) (A.card + 1) ≤ (f A).card := by
        by_cases hA : A = Finset.univ
        · subst A
          have huniv : f Finset.univ = Finset.univ :=
            Finset.eq_univ_of_forall fun x => hfext (Finset.mem_univ x)
          rw [Finset.card_univ, huniv, Finset.card_univ]
          exact min_le_left _ _
        · obtain ⟨y, hyA, hyf⟩ := hgrow f List.mem_cons_self A hne hA
          calc
            min (Fintype.card ι) (A.card + 1) ≤ A.card + 1 := min_le_right _ _
            _ = (insert y A).card := (Finset.card_insert_of_notMem hyA).symm
            _ ≤ (f A).card := Finset.card_le_card (Finset.insert_subset hyf hfext)
      have hrest := ih
        (fun g hg => hext g (List.mem_cons_of_mem f hg))
        (fun g hg => hgrow g (List.mem_cons_of_mem f hg))
        (hne.mono hfext)
      have hbridge : min (Fintype.card ι) (A.card + (steps.length + 1)) ≤
          min (Fintype.card ι) ((f A).card + steps.length) := by
        rcases le_total (Fintype.card ι) (A.card + 1) with h | h
        · exact le_min (min_le_left _ _) (by omega)
        · rw [min_eq_right h] at hstep
          exact le_min (min_le_left _ _) (by omega)
      exact hbridge.trans hrest

/-- The static union of a list of graphs is strongly connected. -/
def SCUnion (Gs : List (Graph ι)) : Prop :=
  ∀ u v, ReflTransGen (fun a b => ∃ G ∈ Gs, Edge G a b) u v

omit [DecidableEq ι] [Fintype ι] in
theorem scUnion_singleton {G : Graph ι} :
    SCUnion [G] ↔ FairClosure.StronglyConnected G.nbr := by
  constructor
  · intro h u v
    exact (h u v).mono fun a b ⟨H, hH, he⟩ => by
      rw [List.mem_singleton] at hH; exact hH ▸ he
  · intro h u v
    exact (h u v).mono fun a b he => ⟨G, List.mem_singleton_self G, he⟩

omit [DecidableEq ι] [Fintype ι] in
/-- A complete product has a strongly connected static union. -/
theorem scUnion_of_complete {Gs : List (Graph ι)} (h : Complete (product Gs)) : SCUnion Gs :=
  fun u v => product_le_union (h u v)

omit [DecidableEq ι] [Fintype ι] in
theorem scUnion_of_subset {Gs Hs : List (Graph ι)} (h : ∀ G ∈ Gs, G ∈ Hs) (hsc : SCUnion Gs) :
    SCUnion Hs := fun u v =>
  (hsc u v).mono fun _ _ ⟨G, hG, he⟩ => ⟨G, h G hG, he⟩

/-- Across a block whose union is strongly connected, the reach set of a nonempty set grows by
one station or is already everything. -/
theorem card_iterImage_ge {Gs : List (Graph ι)} (hsc : SCUnion Gs) {A : Finset ι}
    (hne : A.Nonempty) : min (Fintype.card ι) (A.card + 1) ≤ (iterImage Gs A).card := by
  have h := card_foldl_ge (steps := [iterImage Gs])
    (fun f hf T => by
      rw [List.mem_singleton] at hf
      subst f
      exact subset_iterImage Gs T)
    (fun f hf T hTne hT => by
      rw [List.mem_singleton] at hf
      subst f
      obtain ⟨b, hb⟩ := exists_notMem_of_ne_univ hT
      obtain ⟨a, ha⟩ := hTne
      obtain ⟨x, hx, y, hy, G, hG, he⟩ := crossing_of_path ha hb (hsc a b)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hG
      exact ⟨y, hy, mem_iterImage.mpr ⟨x, hx, product_of_edge hj he⟩⟩)
    hne
  simpa using h

/-- Across `q` strongly connected blocks the reach set grows by `q` or fills the station set. -/
theorem card_iterImage_flatten_ge {blocks : List (List (Graph ι))} (hsc : ∀ b ∈ blocks, SCUnion b)
    {A : Finset ι} (hne : A.Nonempty) :
    min (Fintype.card ι) (A.card + blocks.length) ≤ (iterImage blocks.flatten A).card := by
  have h := card_foldl_ge (steps := blocks.map iterImage)
    (fun f hf T => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
      exact subset_iterImage b T)
    (fun f hf T hTne hT => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
      obtain ⟨c, hc⟩ := hTne
      obtain ⟨d, hd⟩ := exists_notMem_of_ne_univ hT
      obtain ⟨x, hx, y, hy, G, hG, he⟩ := crossing_of_path hc hd (hsc b hb c d)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hG
      exact ⟨y, hy, mem_iterImage.mpr ⟨x, hx, product_of_edge hj he⟩⟩)
    hne
  have hfold : (blocks.map iterImage).foldl (fun T f => f T) A =
      iterImage blocks.flatten A := by
    clear h hsc hne
    induction blocks generalizing A with
    | nil => rfl
    | cons b blocks ih =>
        simp only [List.map_cons, List.foldl_cons, List.flatten_cons, iterImage_append]
        exact ih
  rw [hfold] at h
  simpa using h

/-- `card ι - 1` strongly connected blocks make the product complete. -/
theorem complete_of_blocks {blocks : List (List (Graph ι))} (hsc : ∀ b ∈ blocks, SCUnion b)
    (hlen : Fintype.card ι ≤ blocks.length + 1) : Complete (product blocks.flatten) := by
  intro u v
  have h := card_iterImage_flatten_ge hsc (Finset.singleton_nonempty u)
  rw [Finset.card_singleton] at h
  have hmin : min (Fintype.card ι) (1 + blocks.length) = Fintype.card ι :=
    min_eq_left (by omega)
  rw [hmin] at h
  have huniv := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)
  have hv : v ∈ iterImage blocks.flatten {u} := huniv ▸ Finset.mem_univ v
  obtain ⟨a, ha, hav⟩ := mem_iterImage.mp hv
  exact (Finset.mem_singleton.mp ha) ▸ hav

omit [DecidableEq ι] [Fintype ι] in
theorem flatten_map_singleton (l : List (Graph ι)) : (l.map fun G => [G]).flatten = l := by
  induction l with
  | nil => rfl
  | cons G l ih => simp [ih]

/-- Per-round strong connectivity: `card ι - 1` rounds suffice. -/
theorem complete_of_stronglyConnected {Gs : List (Graph ι)}
    (hsc : ∀ G ∈ Gs, FairClosure.StronglyConnected G.nbr)
    (hlen : Fintype.card ι ≤ Gs.length + 1) : Complete (product Gs) := by
  have h := complete_of_blocks (blocks := Gs.map fun G => [G])
    (fun b hb => by
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hb
      exact scUnion_singleton.mpr (hsc G hG))
    (by simpa using hlen)
  rwa [flatten_map_singleton] at h

omit [DecidableEq ι] [Fintype ι] in
/-- The first `q * B` rounds are `q` consecutive windows of length `B`. -/
theorem prefixList_eq_windows (G : ℕ → Graph ι) (q B : ℕ) :
    prefixList G (q * B) = ((List.range q).map fun i => segment G (i * B) B).flatten := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← ih, List.map_singleton,
      List.flatten_singleton, prefixList, Nat.succ_mul, segment_add, Nat.zero_add]

/-- Sliding-window joint strong connectivity: `(card ι - 1) * B` rounds suffice. -/
theorem complete_of_window (G : ℕ → Graph ι) {B : ℕ} (hB : ∀ k, SCUnion (segment G k B))
    {q : ℕ} (hq : Fintype.card ι ≤ q + 1) : Complete (prefixProduct G (q * B)) := by
  rw [prefixProduct, prefixList_eq_windows]
  refine complete_of_blocks (fun b hb => ?_) (by simpa using hq)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact hB (i * B)

omit [DecidableEq ι] [Fintype ι] in
/-- Completeness of a middle segment gives completeness of any segment around it. -/
theorem complete_segment_of_middle (G : ℕ → Graph ι) {k a b c : ℕ}
    (h : Complete (product (segment G (k + a) b))) :
    Complete (product (segment G k (a + b + c))) := by
  intro u v
  rw [segment_add, segment_add, product_append, product_append]
  exact le_comp_right (product_refl _) (le_comp_left (product_refl _) (h u v))

omit [DecidableEq ι] [Fintype ι] in
theorem exists_align {B : ℕ} (hB : 0 < B) (k : ℕ) : ∃ d, d < B ∧ ∃ i, k + d = i * B := by
  have hmod := Nat.mod_lt k hB
  have hdiv := Nat.div_add_mod k B
  by_cases h : k % B = 0
  · exact ⟨0, hB, k / B, by rw [Nat.mul_comm]; omega⟩
  · refine ⟨B - k % B, by omega, k / B + 1, ?_⟩
    rw [Nat.succ_mul, Nat.mul_comm]
    omega

/-- Aligned blocks from an arbitrary starting round: `card ι * B - 1` rounds suffice, the
`B - 1` phase penalty included. -/
theorem complete_of_aligned (G : ℕ → Graph ι) {B : ℕ} (hB : 0 < B)
    (halign : ∀ i, SCUnion (segment G (i * B) B)) {n : ℕ} (hn : Fintype.card ι ≤ n + 1)
    (k : ℕ) : Complete (product (segment G k ((n + 1) * B - 1))) := by
  obtain ⟨d, hd, i, hi⟩ := exists_align hB k
  have hmid : Complete (product (segment G (k + d) (n * B))) := by
    rw [hi]
    have : segment G (i * B) (n * B) = ((List.range n).map fun j => segment G ((i + j) * B) B).flatten := by
      clear hn hi hd
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.flatten_append, ← ih, List.map_singleton,
          List.flatten_singleton, Nat.succ_mul, segment_add, Nat.add_mul]
    rw [this]
    refine complete_of_blocks (fun b hb => ?_) (by simp; exact hn)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    exact halign (i + j)
  have hsplit : (n + 1) * B - 1 = d + n * B + (B - 1 - d) := by
    rw [Nat.succ_mul]; omega
  rw [hsplit]
  exact complete_segment_of_middle G hmid

/-- Every tail union is strongly connected. -/
def TailSC (G : ℕ → Graph ι) : Prop :=
  ∀ k u v, ReflTransGen (fun a b => ∃ t, k ≤ t ∧ Edge (G t) a b) u v

theorem iterImage_segment_mono (G : ℕ → Graph ι) (k : ℕ) {h h' : ℕ} (hh : h ≤ h') (A : Finset ι) :
    iterImage (segment G k h) A ⊆ iterImage (segment G k h') A := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := mem_iterImage.mp hz
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [segment_add]
  exact mem_iterImage.mpr ⟨a, ha, product_le_append _ _ haz⟩

/-- Under tail strong connectivity, the reach set from round `k` grows within some horizon. -/
theorem tailSC_grow {G : ℕ → Graph ι} (htail : TailSC G) (k : ℕ) {A : Finset ι}
    (hne : A.Nonempty) (q : ℕ) :
    ∃ h, min (Fintype.card ι) (A.card + q) ≤ (iterImage (segment G k h) A).card := by
  induction q with
  | zero => exact ⟨0, by simp⟩
  | succ q ih =>
    obtain ⟨h, hh⟩ := ih
    set A' := iterImage (segment G k h) A with hA'
    by_cases hA : A' = Finset.univ
    · exact ⟨h, by rw [← hA', hA, Finset.card_univ]; exact min_le_left _ _⟩
    · obtain ⟨b, hb⟩ := exists_notMem_of_ne_univ hA
      obtain ⟨a, ha⟩ := hne.mono (subset_iterImage _ A)
      obtain ⟨x, hx, y, hy, t, hkt, he⟩ := crossing_of_path ha hb (htail (k + h) a b)
      refine ⟨t + 1 - k, ?_⟩
      have hyI : y ∈ iterImage (segment G k (t + 1 - k)) A := by
        obtain ⟨x', hx', hxx'⟩ := mem_iterImage.mp hx
        refine mem_iterImage.mpr ⟨x', hx', ?_⟩
        have hsplit : t + 1 - k = h + (t - k - h + 1) := by omega
        rw [hsplit, segment_add, product_append]
        refine ⟨x, hxx', ?_⟩
        refine product_of_edge (Gs := segment G (k + h) (t - k - h + 1)) (j := t - k - h)
          (by simp) ?_
        have : (segment G (k + h) (t - k - h + 1))[t - k - h]'(by simp) = G t := by
          simp only [segment, List.getElem_map, List.getElem_range]
          congr 1; omega
        rw [this]; exact he
      have hsub : insert y A' ⊆ iterImage (segment G k (t + 1 - k)) A :=
        Finset.insert_subset hyI (iterImage_segment_mono G k (by omega) A)
      calc min (Fintype.card ι) (A.card + (q + 1))
          ≤ min (Fintype.card ι) (A'.card + 1) := by
            rcases le_total (Fintype.card ι) (A.card + q) with h1 | h1
            · exact le_min (min_le_left _ _) (by rw [min_eq_left h1] at hh; omega)
            · exact le_min (min_le_left _ _) (by rw [min_eq_right h1] at hh; omega)
        _ ≤ A'.card + 1 := min_le_right _ _
        _ = (insert y A').card := (Finset.card_insert_of_notMem hy).symm
        _ ≤ _ := Finset.card_le_card hsub

/-- Tail strong connectivity is exactly eventual completeness from every starting round. No
uniform horizon follows. -/
theorem tailSC_iff_eventually_complete (G : ℕ → Graph ι) :
    TailSC G ↔ ∀ k, ∃ h, Complete (product (segment G k h)) := by
  constructor
  · intro htail k
    have hu : ∀ u : ι, ∃ h, ∀ v, product (segment G k h) u v := by
      intro u
      obtain ⟨h, hh⟩ := tailSC_grow htail k (Finset.singleton_nonempty u) (Fintype.card ι - 1)
      refine ⟨h, fun v => ?_⟩
      rw [Finset.card_singleton] at hh
      have hcard : Fintype.card ι ≤ (iterImage (segment G k h) {u}).card := by
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨u⟩
        have : min (Fintype.card ι) (1 + (Fintype.card ι - 1)) = Fintype.card ι :=
          min_eq_left (by omega)
        rw [this] at hh; exact hh
      have huniv := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
      obtain ⟨a, ha, hav⟩ := mem_iterImage.mp (huniv ▸ Finset.mem_univ v)
      exact (Finset.mem_singleton.mp ha) ▸ hav
    choose h hh using hu
    refine ⟨Finset.univ.sup h, fun u v => ?_⟩
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := h) (Finset.mem_univ u))
    rw [he, segment_add]
    exact product_le_append _ _ (hh u v)
  · intro h k u v
    obtain ⟨hz, hc⟩ := h k
    exact (product_le_union (hc u v)).mono fun a b ⟨H, hH, he⟩ => by
      obtain ⟨j, _, rfl⟩ := mem_segment.mp hH
      exact ⟨k + j, by omega, he⟩

end Bounds

/-! ## Families: identity padding and stars

Identity rounds change nothing, so a sequence interleaved with identity rounds has the product
of its active rounds: the `B`-window bound is attained by any per-round family padded to
period `B`. The bidirectional star centred at `c` is strongly connected with diameter two, yet a
sequence of stars with fresh centres grows the reach set of a seed by exactly one station per
round.
-/

section Families

variable [DecidableEq ι] [Fintype ι]

/-- Every station reads itself only. -/
def identityGraph : Graph ι := ⟨fun v => {v}, fun v => Finset.mem_singleton_self v⟩

/-- Every station reads every station. -/
def completeGraph : Graph ι := ⟨fun _ => Finset.univ, fun _ => Finset.mem_univ _⟩

/-- The bidirectional star centred at `c`. -/
def star (c : ι) : Graph ι :=
  ⟨fun v => if v = c then Finset.univ else {v, c}, fun v => by
    by_cases h : v = c
    · simp [h]
    · simp [h]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem edge_identity {u v : ι} : Edge identityGraph u v ↔ u = v := by
  simp [Edge, identityGraph]

omit [DecidableEq ι] in
theorem edge_complete (u v : ι) : Edge completeGraph u v := Finset.mem_univ u

omit [DecidableEq ι] [Fintype ι] in
theorem product_replicate_identity (k : ℕ) :
    product (List.replicate k (identityGraph : Graph ι)) = Eq := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, product_cons, ih]
    funext u v
    apply propext
    constructor
    · rintro ⟨z, hz, rfl⟩; exact edge_identity.mp hz
    · rintro rfl; exact ⟨u, edge_identity.mpr rfl, rfl⟩

omit [DecidableEq ι] [Fintype ι] in
/-- Identity rounds after a sequence change nothing. -/
theorem product_pad_right (Gs : List (Graph ι)) (k : ℕ) :
    product (Gs ++ List.replicate k identityGraph) = product Gs := by
  rw [product_append, product_replicate_identity, comp_eq]

omit [DecidableEq ι] [Fintype ι] in
/-- Identity rounds before a sequence change nothing. -/
theorem product_pad_left (Gs : List (Graph ι)) (k : ℕ) :
    product (List.replicate k identityGraph ++ Gs) = product Gs := by
  rw [product_append, product_replicate_identity, eq_comp]

/-- Each active round preceded by `B - 1` identity rounds. -/
def interleave (B : ℕ) (Gs : List (Graph ι)) : List (Graph ι) :=
  (Gs.map fun G => List.replicate (B - 1) identityGraph ++ [G]).flatten

omit [DecidableEq ι] [Fintype ι] in
/-- The interleaved sequence has the product of its active rounds. -/
theorem product_interleave (B : ℕ) (Gs : List (Graph ι)) :
    product (interleave B Gs) = product Gs := by
  induction Gs with
  | nil => rfl
  | cons G Gs ih =>
    simp only [interleave, List.map_cons, List.flatten_cons] at *
    rw [product_append, product_pad_left, ih, product_cons, product_cons, product_nil, comp_eq]

omit [DecidableEq ι] [Fintype ι] in
theorem interleave_length {B : ℕ} (hB : 0 < B) (Gs : List (Graph ι)) :
    (interleave B Gs).length = Gs.length * B := by
  induction Gs with
  | nil => simp [interleave]
  | cons G Gs ih =>
    simp only [interleave, List.map_cons, List.flatten_cons, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil] at *
    rw [ih, Nat.succ_mul]
    omega

/-- A delayed sequence: identities for `L` rounds, then the complete graph forever. Every
tail union is strongly connected, and the prefix product is complete only from `L + 1`. -/
def delayed (L : ℕ) : ℕ → Graph ι := fun t => if t < L then identityGraph else completeGraph

omit [DecidableEq ι] in
theorem delayed_tailSC (L : ℕ) : TailSC (delayed (ι := ι) L) := by
  intro k u v
  refine ReflTransGen.single ⟨max k L, le_max_left _ _, ?_⟩
  simp [delayed, edge_complete]

omit [DecidableEq ι] in
theorem prefixProduct_delayed_le (L : ℕ) {t : ℕ} (ht : t ≤ L) :
    prefixProduct (delayed (ι := ι) L) t = Eq := by
  have : prefixList (delayed (ι := ι) L) t = List.replicate t identityGraph := by
    apply List.ext_getElem (by simp)
    intro j hj _
    simp only [prefixList, segment, List.getElem_map, List.getElem_range, List.getElem_replicate,
      delayed, Nat.zero_add]
    rw [if_pos (by simp at hj; omega)]
  rw [prefixProduct, this, product_replicate_identity]

omit [DecidableEq ι] in
theorem prefixProduct_delayed_complete (L : ℕ) : Complete (prefixProduct (delayed (ι := ι) L) (L + 1)) := by
  intro u v
  rw [prefixProduct, prefixList, segment_succ, product_append, product_cons, product_nil, comp_eq]
  refine ⟨u, ?_, ?_⟩
  · show prefixProduct (delayed L) L u u
    rw [prefixProduct_delayed_le L le_rfl]
  · simp [delayed, edge_complete]

omit [DecidableEq ι] in
/-- With two distinct stations, no prefix of length at most `L` is complete: the tail
condition gives no uniform horizon. -/
theorem delayed_not_complete {u v : ι} (huv : u ≠ v) (L : ℕ) {t : ℕ} (ht : t ≤ L) :
    ¬Complete (prefixProduct (delayed (ι := ι) L) t) := by
  intro h
  have := h u v
  rw [prefixProduct_delayed_le L ht] at this
  exact huv this

theorem star_stronglyConnected (c : ι) : FairClosure.StronglyConnected (star c).nbr := by
  intro u v
  refine ReflTransGen.head (b := c) ?_ (ReflTransGen.single ?_)
  · show u ∈ (star c).nbr c
    simp [star]
  · show c ∈ (star c).nbr v
    by_cases h : v = c
    · simp [star, h]
    · simp [star, h]

/-- The star adds exactly its centre to a nonempty set that lacks it. -/
theorem image_star {c : ι} {A : Finset ι} (hne : A.Nonempty) (hc : c ∉ A) :
    image (star c) A = insert c A := by
  ext v
  rw [mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨a, ha, he⟩
    by_cases hv : v = c
    · exact Or.inl hv
    · right
      simp only [Edge, star, if_neg hv, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact ha
      · exact absurd ha hc
  · rintro (rfl | hv)
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, by simp [Edge, star]⟩
    · exact ⟨v, hv, (star c).self v⟩

/-- Stars with fresh, distinct centres grow the reach set by exactly their centres. -/
theorem iterImage_stars {cs : List ι} (hnodup : cs.Nodup) {A : Finset ι} (hne : A.Nonempty)
    (hdisj : ∀ c ∈ cs, c ∉ A) : iterImage (cs.map star) A = A ∪ cs.toFinset := by
  induction cs generalizing A with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, iterImage_cons, image_star hne (hdisj c List.mem_cons_self)]
    rw [ih (List.nodup_cons.mp hnodup).2 (Finset.insert_nonempty c A) fun d hd => ?_]
    · ext v; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    · rw [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.mp hnodup).1 (h ▸ hd), hdisj d (List.mem_cons_of_mem c hd)⟩

/-- Fewer than `card ι - 1` fresh stars never complete: the per-round bound is attained. -/
theorem stars_not_complete {cs : List ι} (hnodup : cs.Nodup) {u : ι} (hu : u ∉ cs)
    (hlen : cs.length + 1 < Fintype.card ι) : ¬Complete (product (cs.map star)) := by
  intro h
  have himg : iterImage (cs.map star) {u} = Finset.univ :=
    Finset.eq_univ_of_forall fun v => mem_iterImage.mpr ⟨u, Finset.mem_singleton_self u, h u v⟩
  rw [iterImage_stars hnodup (Finset.singleton_nonempty u)
    (fun c hc hcu => hu ((Finset.mem_singleton.mp hcu) ▸ hc))] at himg
  have := congrArg Finset.card himg
  rw [Finset.card_univ, Finset.card_union_of_disjoint
    (Finset.disjoint_singleton_left.mpr (List.mem_toFinset.not.mpr hu)),
    Finset.card_singleton, List.toFinset_card_of_nodup hnodup] at this
  omega

/-- The padded star family: fewer than `(card ι - 1) * B` rounds never complete. -/
theorem interleave_stars_not_complete (B : ℕ) {cs : List ι} (hnodup : cs.Nodup) {u : ι}
    (hu : u ∉ cs) (hlen : cs.length + 1 < Fintype.card ι) :
    ¬Complete (product (interleave B (cs.map star) ++ List.replicate (B - 1) identityGraph)) := by
  rw [product_pad_right, product_interleave]
  exact stars_not_complete hnodup hu hlen

end Families

/-! ## The padded star family as an infinite sequence

A star at every round `t` with `t % B = B - 1`, centred at the `t / B`-th listed centre or at
`c₀` past the list, and the identity elsewhere. Every window of `B` rounds contains a star, so
the sequence satisfies the sliding-window discipline; its prefix of `(card ι - 1) B - 1`
rounds is not complete when the listed centres are `card ι - 2` fresh distinct stations, so the
`(card ι - 1) B` bound is sharp.
-/

section PaddedStars

variable [DecidableEq ι] [Fintype ι]

/-- The padded star sequence. -/
def paddedStars (B : ℕ) (cs : List ι) (c₀ : ι) : ℕ → Graph ι := fun t =>
  if t % B = B - 1 then star (cs.getD (t / B) c₀) else identityGraph

/-- Every window of `B` rounds contains a star. -/
theorem paddedStars_window {B : ℕ} (hB : 0 < B) (cs : List ι) (c₀ : ι) (k : ℕ) :
    SCUnion (segment (paddedStars B cs c₀) k B) := by
  have hk := Nat.div_add_mod k B
  have hr := Nat.mod_lt k hB
  set j := B - 1 - k % B with hj
  have hjB : j < B := by omega
  have hmod : (k + j) % B = B - 1 := by
    have : k + j = B * (k / B) + (B - 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hstar : paddedStars B cs c₀ (k + j) = star (cs.getD ((k + j) / B) c₀) := by
    simp [paddedStars, hmod]
  refine scUnion_of_subset (Gs := [star (cs.getD ((k + j) / B) c₀)]) (fun G hG => ?_)
    (scUnion_singleton.mpr (star_stronglyConnected _))
  rw [List.mem_singleton] at hG
  rw [hG, mem_segment]
  exact ⟨j, hjB, hstar⟩

theorem segment_paddedStars_block {B : ℕ} (hB : 0 < B) (cs : List ι) (c₀ : ι) (m : ℕ) :
    segment (paddedStars B cs c₀) (m * B) B =
      List.replicate (B - 1) identityGraph ++ [star (cs.getD m c₀)] := by
  apply List.ext_getElem (by simp; omega)
  intro j hj _
  simp only [segment, List.getElem_map, List.getElem_range]
  have hjB : j < B := by simpa using hj
  have hmod : (m * B + j) % B = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjB]
  have hdiv : (m * B + j) / B = m := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hjB, Nat.add_zero]
  by_cases hlast : j = B - 1
  · subst hlast
    rw [List.getElem_append_right (by simp)]
    simp [paddedStars, hmod, hdiv]
  · rw [List.getElem_append_left (by simp; omega)]
    simp [paddedStars, hmod, hlast]

theorem segment_paddedStars_tail {B : ℕ} (hB : 0 < B) (cs : List ι) (c₀ : ι) (m : ℕ) :
    segment (paddedStars B cs c₀) (m * B) (B - 1) = List.replicate (B - 1) identityGraph := by
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [segment, List.getElem_map, List.getElem_range, List.getElem_replicate]
  have hjB : j < B - 1 := by simpa using hj
  have hmod : (m * B + j) % B = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp [paddedStars, hmod, Nat.ne_of_lt hjB]

/-- The first `m * B` rounds are the interleaving of the first `m` listed stars. -/
theorem prefixList_paddedStars {B : ℕ} (hB : 0 < B) (cs : List ι) (c₀ : ι) {m : ℕ}
    (hm : m ≤ cs.length) :
    prefixList (paddedStars B cs c₀) (m * B) = interleave B ((cs.take m).map star) := by
  induction m with
  | zero => simp [interleave]
  | succ m ih =>
    rw [prefixList, Nat.succ_mul, segment_add, ← prefixList, ih (by omega), Nat.zero_add,
      segment_paddedStars_block hB, List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [interleave, List.map_append, List.flatten_append, Option.toList_some, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.getD_eq_getElem cs c₀ (by omega)]

/-- The padded star sequence with `card ι - 2` fresh distinct centres is not complete one round
before `(card ι - 1) B`: the sliding-window bound is sharp. -/
theorem paddedStars_not_complete {B : ℕ} (hB : 0 < B) {cs : List ι} (hnodup : cs.Nodup) {u : ι}
    (hu : u ∉ cs) (hlen : cs.length + 1 < Fintype.card ι) (c₀ : ι) :
    ¬Complete (prefixProduct (paddedStars B cs c₀) (cs.length * B + (B - 1))) := by
  rw [prefixProduct, prefixList, segment_add, ← prefixList, prefixList_paddedStars hB cs c₀ le_rfl,
    List.take_length, Nat.zero_add, segment_paddedStars_tail hB]
  exact interleave_stars_not_complete B hnodup hu hlen

/-- The padded star sequence completes at `(card ι - 1) B`: the bound is attained. -/
theorem paddedStars_complete {B : ℕ} (hB : 0 < B) (cs : List ι) (c₀ : ι) {q : ℕ}
    (hq : Fintype.card ι ≤ q + 1) : Complete (prefixProduct (paddedStars B cs c₀) (q * B)) :=
  complete_of_window (paddedStars B cs c₀) (fun k => paddedStars_window hB cs c₀ k) hq

end PaddedStars

/-! ## The in-round order

A firing of `i` under `G` is one canonical sweep of the graph masked to `i`: every other
station reads only itself. So any firing word folds exactly into a longer graph sequence
under one fixed order, one masked graph per firing. The fold is exact in firings and
not free in coverage rounds; the collector-chain exhibit shows the order can save a factor
of the station count on one fixed graph.
-/

section Order

variable {S : Type*} [SemilatticeSup S] [DecidableEq ι] [Fintype ι]

/-- The graph masked to `i`: station `i` reads its neighbourhood, every other station reads
only itself. -/
def maskGraph (G : Graph ι) (i : ι) : Graph ι :=
  ⟨fun v => if v = i then G.nbr i else {v}, fun v => by
    by_cases h : v = i
    · subst h; simp [G.self]
    · simp [h]⟩

omit [Fintype ι] in
theorem edge_maskGraph (G : Graph ι) (i u v : ι) : Edge (maskGraph G i) u v ↔ masked G i u v := by
  simp only [Edge, maskGraph, masked]
  by_cases h : v = i
  · subst h; simp
  · simp [h]

omit [Fintype ι] in
theorem fire_maskGraph_self (G : Graph ι) (i : ι) (x : ι → S) :
    fire (maskGraph G i) i x = fire G i x := by
  funext v
  by_cases hv : v = i
  · subst hv
    unfold fire
    rw [joinUpdate_apply_self, joinUpdate_apply_self]
    simp [maskGraph]
  · unfold fire
    rw [joinUpdate_apply_ne _ _ hv, joinUpdate_apply_ne _ _ hv]

omit [Fintype ι] in
theorem fire_maskGraph_ne (G : Graph ι) {i j : ι} (hij : j ≠ i) (x : ι → S) :
    fire (maskGraph G i) j x = x := by
  funext v
  by_cases hv : v = j
  · subst hv
    unfold fire
    rw [joinUpdate_apply_self]
    simp [maskGraph, hij]
  · unfold fire
    rw [joinUpdate_apply_ne _ _ hv]

omit [Fintype ι] in
/-- Firing the same station twice is firing it once. -/
theorem fire_idem (G : Graph ι) (i : ι) (x : ι → S) : fire G i (fire G i x) = fire G i x := by
  funext v
  by_cases hv : v = i
  · subst hv
    show joinUpdate G.nbr G.self v (joinUpdate G.nbr G.self v x) v = joinUpdate G.nbr G.self v x v
    rw [joinUpdate_apply_self]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun u hu => ?_
      by_cases hu' : u = v
      · subst hu'; exact le_rfl
      · rw [joinUpdate_apply_ne _ _ hu', joinUpdate_apply_self]; exact Finset.le_sup' x hu
    · exact Finset.le_sup' _ (G.self v)
  · unfold fire
    rw [joinUpdate_apply_ne _ _ hv, joinUpdate_apply_ne _ _ hv]

omit [Fintype ι] in
/-- One sweep of the masked graph under any word is the single firing when the word contains
`i`, and nothing otherwise. -/
theorem stepWord_maskGraph (G : Graph ι) (i : ι) (w : List ι) (x : ι → S) :
    stepWord (fire (maskGraph G i)) w x = if i ∈ w then fire G i x else x := by
  induction w generalizing x with
  | nil => simp
  | cons j w ih =>
    rw [stepWord_cons, ih]
    by_cases hj : j = i
    · subst hj
      rw [fire_maskGraph_self]
      simp only [List.mem_cons, true_or, if_true]
      split_ifs with h
      · exact fire_idem G j x
      · rfl
    · rw [fire_maskGraph_ne G hj]
      have : ¬i = j := fun h => hj h.symm
      simp [this]

omit [Fintype ι] in
/-- Exact folding: a firing word is a sequence of masked graphs, each swept once by any
coverage word. -/
theorem stepWord_eq_run_masked (G : Graph ι) (w : List ι) (x : ι → S) {sweeps : List (List ι)}
    (hlen : sweeps.length = w.length) (hcov : ∀ r ∈ sweeps, Covers r) :
    stepWord (fire G) w x = run (List.zipWith (fun i r => (maskGraph G i, r)) w sweeps) x := by
  induction w generalizing x sweeps with
  | nil => simp
  | cons i w ih =>
    cases sweeps with
    | nil => simp at hlen
    | cons r sweeps =>
      rw [List.zipWith_cons_cons, run_cons, stepWord_cons, stepWord_maskGraph,
        if_pos (hcov r List.mem_cons_self i)]
      exact ih _ (by simpa using hlen) fun r' hr' => hcov r' (List.mem_cons_of_mem r hr')

end Order

/-! ## The meet dual

Replace the semilattice by its opposite: the meet exchange is the join exchange on the dual
order, with the same graphs, words, masked relations, and products. Every fixed-seed statement
transfers; the strict pair swaps ends.
-/

section Meet

variable {S : Type*} [SemilatticeInf S] [DecidableEq ι] [Fintype ι]

/-- Firing under the meet: station `i` takes the meet over the stations it reads. -/
def meetFire (G : Graph ι) (i : ι) (x : ι → S) : ι → S :=
  Function.update x i ((G.nbr i).inf' ⟨i, G.self i⟩ x)

/-- Running a schedule under the meet. -/
def meetRun : Schedule ι → (ι → S) → ι → S
  | [], x => x
  | (G, w) :: rest, x => meetRun rest (stepWord (meetFire G) w x)

omit [Fintype ι] in
theorem meetFire_eq_dual (G : Graph ι) (i : ι) (x : ι → S) :
    meetFire G i x = fun v => OrderDual.ofDual (fire (S := Sᵒᵈ) G i (fun u => OrderDual.toDual (x u)) v) := by
  funext v
  by_cases hv : v = i
  · subst hv
    simp only [meetFire, fire, joinUpdate, Function.update_self]
    exact (Finset.ofDual_sup' ⟨v, G.self v⟩ fun u => OrderDual.toDual (x u)).symm
  · simp [meetFire, fire, joinUpdate, hv]

omit [Fintype ι] in
theorem stepWord_meetFire_eq_dual (G : Graph ι) (w : List ι) (x : ι → S) :
    stepWord (meetFire G) w x =
      fun v => OrderDual.ofDual (stepWord (fire (S := Sᵒᵈ) G) w (fun u => OrderDual.toDual (x u)) v) := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => rw [stepWord_cons, ih, meetFire_eq_dual]; rfl

omit [Fintype ι] in
theorem meetRun_eq_dual (sched : Schedule ι) (x : ι → S) :
    meetRun sched x =
      fun v => OrderDual.ofDual (run (S := Sᵒᵈ) sched (fun u => OrderDual.toDual (x u)) v) := by
  induction sched generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨G, w⟩ := p
    simp only [meetRun, run_cons]
    rw [ih, stepWord_meetFire_eq_dual]
    rfl

/-- Every seed reaches the global meet after every covering schedule over `Gs` exactly when
the one-hop product of `Gs` is complete. -/
theorem meet_agree_iff_complete [Nonempty ι] (Gs : List (Graph ι)) (hnt : ∃ b c : S, b < c) :
    (∀ (x : ι → S) (sched : Schedule ι), graphs sched = Gs → Covering sched →
      meetRun sched x = fun _ => Finset.univ.inf' Finset.univ_nonempty x) ↔
      Complete (product Gs) := by
  obtain ⟨b, c, hbc⟩ := hnt
  rw [← agree_iff_complete (S := Sᵒᵈ) Gs ⟨OrderDual.toDual c, OrderDual.toDual b, hbc⟩]
  constructor
  · intro h x sched hg hcov
    have hx := h (fun u => OrderDual.ofDual (x u)) sched hg hcov
    rw [meetRun_eq_dual] at hx
    funext v
    have hv := congrArg OrderDual.toDual (congrFun hx v)
    rw [OrderDual.toDual_ofDual, Finset.toDual_inf'] at hv
    exact hv
  · intro h x sched hg hcov
    have hx := h (fun u => OrderDual.toDual (x u)) sched hg hcov
    rw [meetRun_eq_dual]
    funext v
    rw [congrFun hx v]
    exact Finset.ofDual_sup' Finset.univ_nonempty _

end Meet

/-! ## Exhibits

Carriers decided at station count three and four, over the powerset semilattice with singleton
seeds, so the state at a station is literally its ancestor set.
-/

section Exhibits

instance decidableComp [Fintype ι] {R T : Rel ι} [DecidableRel R] [DecidableRel T] :
    DecidableRel (R ∘r T) := fun u v =>
  inferInstanceAs (Decidable (∃ z, R u z ∧ T z v))

instance decidableProduct [DecidableEq ι] [Fintype ι] :
    ∀ Gs : List (Graph ι), DecidableRel (product Gs)
  | [] => inferInstanceAs (DecidableRel (Eq : ι → ι → Prop))
  | G :: Gs =>
    haveI := decidableProduct Gs
    inferInstanceAs (DecidableRel (Edge G ∘r product Gs))

instance decidableMasked [DecidableEq ι] (G : Graph ι) (i : ι) : DecidableRel (masked G i) :=
  fun u v => inferInstanceAs (Decidable ((v = i ∧ Edge G u i) ∨ (v ≠ i ∧ u = v)))

instance decidableWordRel [DecidableEq ι] [Fintype ι] (G : Graph ι) :
    ∀ w : List ι, DecidableRel (wordRel G w)
  | [] => inferInstanceAs (DecidableRel (Eq : ι → ι → Prop))
  | i :: w =>
    haveI := decidableWordRel G w
    inferInstanceAs (DecidableRel (masked G i ∘r wordRel G w))

instance decidableComplete [Fintype ι] {R : Rel ι} [DecidableRel R] : Decidable (Complete R) :=
  inferInstanceAs (Decidable (∀ u v, R u v))

/-- Singleton seeds over the powerset: the value at a station is its ancestor set. -/
def singletons (n : ℕ) : Fin n → Finset (Fin n) := fun i => {i}

/-- The directed three-cycle `0 → 1 → 2 → 0`. -/
def cycle3 : Graph (Fin 3) := withSelf ![{2}, {0}, {1}]

/-- Static reachability of the cycle is complete in two hops, yet the reverse sweep leaves
station `2` without the seed of `0`. -/
theorem cycle3_closure :
    Complete (product [cycle3, cycle3]) ∧ ¬Complete (wordRel cycle3 [2, 1, 0]) ∧
      stepWord (fire cycle3) [2, 1, 0] (singletons 3) = ![{0, 1, 2}, {0, 1}, {1, 2}] := by
  decide

/-- The directed path `0 → 1 → 2`. -/
def path3 : Graph (Fin 3) := withSelf ![∅, {0}, {1}]

/-- Forward order cascades, reverse order realizes exactly the one-hop relation. -/
theorem path3_forward_reverse :
    stepWord (fire path3) [0, 1, 2] (singletons 3) = ![{0}, {0, 1}, {0, 1, 2}] ∧
      stepWord (fire path3) [2, 1, 0] (singletons 3) = ![{0}, {0, 1}, {1, 2}] ∧
      (∀ u v, wordRel path3 [2, 1, 0] u v ↔ Edge path3 u v) ∧
      ∃ u v, wordRel path3 [0, 1, 2] u v ∧ ¬Edge path3 u v := by
  decide

set_option maxRecDepth 16384 in
/-- No single canonical forward sweep of any reflexive graph realizes the one-hop map of the
path: the fold from reverse order to forward order costs rounds. -/
theorem path3_fold_loss :
    ∀ f : Fin 3 → Finset (Fin 3), ∃ u v, ¬(wordRel (withSelf f) [0, 1, 2] u v ↔ Edge path3 u v) := by
  decide

/-- Three rounds carrying the edges `1 → 2`, then `0 → 1`, then `2 → 0`. -/
def wrongOrder : List (Graph (Fin 3)) := [withSelf ![∅, ∅, {1}], withSelf ![∅, {0}, ∅], withSelf ![{2}, ∅, ∅]]

/-- The static union of the three rounds. -/
def wrongUnion : Graph (Fin 3) := withSelf ![{2}, {0}, {1}]

/-- The static union is strongly connected, yet the seed of `0` never reaches `2`; identity
rounds after the three change nothing. -/
theorem union_no_bound :
    (∀ u v, Edge wrongUnion u v ↔ ∃ G ∈ wrongOrder, Edge G u v) ∧
      Complete (product [wrongUnion, wrongUnion]) ∧
      ∀ k, ¬product (wrongOrder ++ List.replicate k identityGraph) 0 2 := by
  refine ⟨by decide, by decide, fun k => ?_⟩
  rw [product_pad_right]
  decide

/-- The collector chain on four stations: every station feeds `0`, and `0 → 1 → 2 → 3`. -/
def collector : Graph (Fin 4) := withSelf ![{1, 2, 3}, {0}, {1}, {2}]

/-- The forward sweep agrees in one round; against every order, three rounds are needed. -/
theorem collector_order_gap :
    Complete (wordRel collector [0, 1, 2, 3]) ∧ ¬Complete (product [collector, collector]) ∧
      Complete (product [collector, collector, collector]) := by
  decide

/-- Stars with fresh centres on four stations: two rounds leave a pair apart, three complete;
padded to period two, five rounds leave a pair apart and six complete. -/
theorem star4_bounds :
    ¬Complete (product [star (1 : Fin 4), star 2]) ∧
      Complete (product [star (1 : Fin 4), star 2, star 3]) ∧
      ¬Complete (product (interleave 2 [star (1 : Fin 4), star 2] ++ [identityGraph])) ∧
      Complete (product (interleave 2 [star (1 : Fin 4), star 2, star 3])) := by
  decide

/-- Every window of two rounds in the padded star sequence contains a graph whose square is
complete, hence a strongly connected one: the sequence is a sliding-window carrier. -/
theorem star4_windows :
    ∀ k : Fin 5,
      ∃ G ∈ ((interleave 2 [star (1 : Fin 4), star 2, star 3]).drop k).take 2,
        Complete (product [G, G]) := by
  decide

end Exhibits

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.TemporalExchange.Edge.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.Edge.refl

/-- info: 'MinervaOrder.TemporalExchange.edge_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.edge_eq

/-- info: 'MinervaOrder.TemporalExchange.comp_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.comp_refl

/-- info: 'MinervaOrder.TemporalExchange.comp_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.comp_mono

/-- info: 'MinervaOrder.TemporalExchange.le_comp_right' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.le_comp_right

/-- info: 'MinervaOrder.TemporalExchange.le_comp_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.le_comp_left

/-- info: 'MinervaOrder.TemporalExchange.product_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_nil

/-- info: 'MinervaOrder.TemporalExchange.product_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_cons

/-- info: 'MinervaOrder.TemporalExchange.product_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_refl

/-- info: 'MinervaOrder.TemporalExchange.product_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_append

/-- info: 'MinervaOrder.TemporalExchange.product_le_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_le_append

/-- info: 'MinervaOrder.TemporalExchange.product_of_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_of_edge

/-- info: 'MinervaOrder.TemporalExchange.product_le_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_le_union

/-- info: 'MinervaOrder.TemporalExchange.masked_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.masked_refl

/-- info: 'MinervaOrder.TemporalExchange.masked_le_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.masked_le_edge

/-- info: 'MinervaOrder.TemporalExchange.wordRel_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_nil

/-- info: 'MinervaOrder.TemporalExchange.wordRel_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_cons

/-- info: 'MinervaOrder.TemporalExchange.wordRel_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_refl

/-- info: 'MinervaOrder.TemporalExchange.wordRel_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_append

/-- info: 'MinervaOrder.TemporalExchange.edge_le_wordRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.edge_le_wordRel

/-- info: 'MinervaOrder.TemporalExchange.wordRel_le_anc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_le_anc

/-- info: 'MinervaOrder.TemporalExchange.schedRel_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.schedRel_nil

/-- info: 'MinervaOrder.TemporalExchange.schedRel_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.schedRel_cons

/-- info: 'MinervaOrder.TemporalExchange.schedRel_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.schedRel_refl

/-- info: 'MinervaOrder.TemporalExchange.product_le_schedRel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_le_schedRel

/-- info: 'MinervaOrder.TemporalExchange.schedRel_le_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.schedRel_le_union

/-- info: 'MinervaOrder.TemporalExchange.run_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.run_nil

/-- info: 'MinervaOrder.TemporalExchange.run_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.run_cons

/-- info: 'MinervaOrder.TemporalExchange.le_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.le_joinMap

/-- info: 'MinervaOrder.TemporalExchange.joinMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.joinMap_le

/-- info: 'MinervaOrder.TemporalExchange.joinMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.joinMap_congr

/-- info: 'MinervaOrder.TemporalExchange.joinMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.joinMap_comp

/-- info: 'MinervaOrder.TemporalExchange.fire_eq_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.fire_eq_joinMap

/-- info: 'MinervaOrder.TemporalExchange.stepWord_eq_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.stepWord_eq_joinMap

/-- info: 'MinervaOrder.TemporalExchange.run_eq_joinMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.run_eq_joinMap

/-- info: 'MinervaOrder.TemporalExchange.product_le_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_le_run

/-- info: 'MinervaOrder.TemporalExchange.run_le_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.run_le_global

/-- info: 'MinervaOrder.TemporalExchange.mem_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.mem_image

/-- info: 'MinervaOrder.TemporalExchange.subset_image' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.subset_image

/-- info: 'MinervaOrder.TemporalExchange.suppressWord_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.suppressWord_covers

/-- info: 'MinervaOrder.TemporalExchange.wordRel_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_outside

/-- info: 'MinervaOrder.TemporalExchange.wordRel_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_inside

/-- info: 'MinervaOrder.TemporalExchange.wordRel_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.wordRel_suppress

/-- info: 'MinervaOrder.TemporalExchange.iterImage_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_nil

/-- info: 'MinervaOrder.TemporalExchange.iterImage_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_cons

/-- info: 'MinervaOrder.TemporalExchange.iterImage_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_append

/-- info: 'MinervaOrder.TemporalExchange.mem_iterImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.mem_iterImage

/-- info: 'MinervaOrder.TemporalExchange.subset_iterImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.subset_iterImage

/-- info: 'MinervaOrder.TemporalExchange.iterImage_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_mono

/-- info: 'MinervaOrder.TemporalExchange.graphs_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.graphs_suppress

/-- info: 'MinervaOrder.TemporalExchange.covering_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.covering_suppress

/-- info: 'MinervaOrder.TemporalExchange.schedRel_suppress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.schedRel_suppress

/-- info: 'MinervaOrder.TemporalExchange.product_iff_forall_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_iff_forall_schedules

/-- info: 'MinervaOrder.TemporalExchange.global_pairSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.global_pairSeed

/-- info: 'MinervaOrder.TemporalExchange.run_pairSeed_eq_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.run_pairSeed_eq_low

/-- info: 'MinervaOrder.TemporalExchange.agree_iff_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.agree_iff_complete

/-- info: 'MinervaOrder.TemporalExchange.segment_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_zero

/-- info: 'MinervaOrder.TemporalExchange.segment_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_length

/-- info: 'MinervaOrder.TemporalExchange.segment_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_add

/-- info: 'MinervaOrder.TemporalExchange.segment_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_succ

/-- info: 'MinervaOrder.TemporalExchange.mem_segment' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.mem_segment

/-- info: 'MinervaOrder.TemporalExchange.prefixProduct_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.prefixProduct_mono

/-- info: 'MinervaOrder.TemporalExchange.complete_prefix_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_prefix_mono

/-- info: 'MinervaOrder.TemporalExchange.exists_pair_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.exists_pair_missing

/-- info: 'MinervaOrder.TemporalExchange.suppress_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.suppress_append

/-- info: 'MinervaOrder.TemporalExchange.suppressPrefix_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.suppressPrefix_succ

/-- info: 'MinervaOrder.TemporalExchange.never_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.never_agrees

/-- info: 'MinervaOrder.TemporalExchange.agreeBy_iff_complete_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.agreeBy_iff_complete_prefix

/-- info: 'MinervaOrder.TemporalExchange.crossing_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.crossing_of_path

/-- info: 'MinervaOrder.TemporalExchange.exists_notMem_of_ne_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.exists_notMem_of_ne_univ

/-- info: 'MinervaOrder.TemporalExchange.card_foldl_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.card_foldl_ge

/-- info: 'MinervaOrder.TemporalExchange.scUnion_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.scUnion_singleton

/-- info: 'MinervaOrder.TemporalExchange.scUnion_of_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.scUnion_of_complete

/-- info: 'MinervaOrder.TemporalExchange.scUnion_of_subset' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.scUnion_of_subset

/-- info: 'MinervaOrder.TemporalExchange.card_iterImage_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.card_iterImage_ge

/-- info: 'MinervaOrder.TemporalExchange.card_iterImage_flatten_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.card_iterImage_flatten_ge

/-- info: 'MinervaOrder.TemporalExchange.complete_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_of_blocks

/-- info: 'MinervaOrder.TemporalExchange.flatten_map_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.flatten_map_singleton

/-- info: 'MinervaOrder.TemporalExchange.complete_of_stronglyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_of_stronglyConnected

/-- info: 'MinervaOrder.TemporalExchange.prefixList_eq_windows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.prefixList_eq_windows

/-- info: 'MinervaOrder.TemporalExchange.complete_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_of_window

/-- info: 'MinervaOrder.TemporalExchange.complete_segment_of_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_segment_of_middle

/-- info: 'MinervaOrder.TemporalExchange.exists_align' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.exists_align

/-- info: 'MinervaOrder.TemporalExchange.complete_of_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.complete_of_aligned

/-- info: 'MinervaOrder.TemporalExchange.iterImage_segment_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_segment_mono

/-- info: 'MinervaOrder.TemporalExchange.tailSC_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.tailSC_grow

/-- info: 'MinervaOrder.TemporalExchange.tailSC_iff_eventually_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.tailSC_iff_eventually_complete

/-- info: 'MinervaOrder.TemporalExchange.edge_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.edge_identity

/-- info: 'MinervaOrder.TemporalExchange.edge_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.edge_complete

/-- info: 'MinervaOrder.TemporalExchange.product_replicate_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_replicate_identity

/-- info: 'MinervaOrder.TemporalExchange.product_pad_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_pad_right

/-- info: 'MinervaOrder.TemporalExchange.product_pad_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_pad_left

/-- info: 'MinervaOrder.TemporalExchange.product_interleave' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.product_interleave

/-- info: 'MinervaOrder.TemporalExchange.interleave_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.interleave_length

/-- info: 'MinervaOrder.TemporalExchange.delayed_tailSC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.delayed_tailSC

/-- info: 'MinervaOrder.TemporalExchange.prefixProduct_delayed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.prefixProduct_delayed_le

/-- info: 'MinervaOrder.TemporalExchange.prefixProduct_delayed_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.prefixProduct_delayed_complete

/-- info: 'MinervaOrder.TemporalExchange.delayed_not_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.delayed_not_complete

/-- info: 'MinervaOrder.TemporalExchange.star_stronglyConnected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.star_stronglyConnected

/-- info: 'MinervaOrder.TemporalExchange.image_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.image_star

/-- info: 'MinervaOrder.TemporalExchange.iterImage_stars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.iterImage_stars

/-- info: 'MinervaOrder.TemporalExchange.stars_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.stars_not_complete

/-- info: 'MinervaOrder.TemporalExchange.interleave_stars_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.interleave_stars_not_complete

/-- info: 'MinervaOrder.TemporalExchange.paddedStars_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.paddedStars_window

/-- info: 'MinervaOrder.TemporalExchange.segment_paddedStars_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_paddedStars_block

/-- info: 'MinervaOrder.TemporalExchange.segment_paddedStars_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.segment_paddedStars_tail

/-- info: 'MinervaOrder.TemporalExchange.prefixList_paddedStars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.prefixList_paddedStars

/-- info: 'MinervaOrder.TemporalExchange.paddedStars_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.paddedStars_not_complete

/-- info: 'MinervaOrder.TemporalExchange.paddedStars_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.paddedStars_complete

/-- info: 'MinervaOrder.TemporalExchange.edge_maskGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.edge_maskGraph

/-- info: 'MinervaOrder.TemporalExchange.fire_maskGraph_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.fire_maskGraph_self

/-- info: 'MinervaOrder.TemporalExchange.fire_maskGraph_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.fire_maskGraph_ne

/-- info: 'MinervaOrder.TemporalExchange.fire_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.fire_idem

/-- info: 'MinervaOrder.TemporalExchange.stepWord_maskGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.stepWord_maskGraph

/-- info: 'MinervaOrder.TemporalExchange.stepWord_eq_run_masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.stepWord_eq_run_masked

/-- info: 'MinervaOrder.TemporalExchange.meetFire_eq_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.meetFire_eq_dual

/-- info: 'MinervaOrder.TemporalExchange.stepWord_meetFire_eq_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.stepWord_meetFire_eq_dual

/-- info: 'MinervaOrder.TemporalExchange.meetRun_eq_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.meetRun_eq_dual

/-- info: 'MinervaOrder.TemporalExchange.meet_agree_iff_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.meet_agree_iff_complete

/-- info: 'MinervaOrder.TemporalExchange.cycle3_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.cycle3_closure

/-- info: 'MinervaOrder.TemporalExchange.path3_forward_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.path3_forward_reverse

/-- info: 'MinervaOrder.TemporalExchange.path3_fold_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.path3_fold_loss

/-- info: 'MinervaOrder.TemporalExchange.union_no_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.union_no_bound

/-- info: 'MinervaOrder.TemporalExchange.collector_order_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.collector_order_gap

/-- info: 'MinervaOrder.TemporalExchange.star4_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.star4_bounds

/-- info: 'MinervaOrder.TemporalExchange.star4_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TemporalExchange.star4_windows
end MinervaOrder.TemporalExchange
