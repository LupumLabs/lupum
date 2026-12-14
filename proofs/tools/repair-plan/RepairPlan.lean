/-!
# Repair-plan synthesis lab

Standalone core Lean 4.31 model (no Mathlib, no imports, zero `sorry`) mechanizing
the core theorems and counterexamples:

1. Epistemic partial-observation semantics (E1, E2), disputed consumer history
   indistinguishability, edited-sibling overwrite, consumer-pass non-provenance (H2),
   and static hindsight-optimality impossibility under early cutoff (E3).
2. Partial-function tool-pin compatibility, constructive clique-extension equivalence
   (S1), non-transitivity, and greedy-order precedence failure.
3. Precedence-constrained batch scheduling: the four-check matching-contraction cycle
   counterexample (H4), unbounded 2x write-isolation gap, and exact `kT + kL`
   optimality for uniform-domain two-layer write isolation (S6).
4. Pin-union preflight barrier (H5 refutation and N2), final-record currentness
   under non-interfering successful steps (N1), and unconditional append-only
   graph retention (N4).
5. Producer selection: outside-demand output collisions (P1), vertex-cover environment
   coupling across disjoint singleton families (P5), and exact inclusion-forest DP
   optimality for genuine laminar families (P3).

Nothing here executes external checkers or mutates a workspace.
-/

namespace RepairPlan

/-! ## Shared finite-list helpers -/

/-- Set-theoretic subset relation on lists. -/
def SubList {α : Type} (xs ys : List α) : Prop :=
  ∀ a, a ∈ xs → a ∈ ys

/-- Strict subset relation on lists. -/
def StrictSubList {α : Type} (xs ys : List α) : Prop :=
  SubList xs ys ∧ ∃ a, a ∈ ys ∧ a ∉ xs

/-- Pairwise disjointness of two lists. -/
def DisjList {α : Type} (xs ys : List α) : Prop :=
  ∀ a, a ∈ xs → a ∉ ys

theorem subList_refl {α : Type} (xs : List α) : SubList xs xs :=
  fun _ h => h

theorem subList_trans {α : Type} {xs ys zs : List α}
    (h1 : SubList xs ys) (h2 : SubList ys zs) : SubList xs zs :=
  fun a ha => h2 a (h1 a ha)

theorem strictSubList_trans {α : Type} {xs ys zs : List α}
    (h1 : StrictSubList xs ys) (h2 : StrictSubList ys zs) : StrictSubList xs zs := by
  refine ⟨subList_trans h1.1 h2.1, ?_⟩
  rcases h2.2 with ⟨a, ha_z, ha_ny⟩
  exact ⟨a, ha_z, fun ha_x => ha_ny (h1.1 a ha_x)⟩

theorem strict_of_sub_strict {α : Type} {xs ys zs : List α}
    (h1 : SubList xs ys) (h2 : StrictSubList ys zs) : StrictSubList xs zs := by
  refine ⟨subList_trans h1 h2.1, ?_⟩
  rcases h2.2 with ⟨a, ha_z, ha_ny⟩
  exact ⟨a, ha_z, fun ha_x => ha_ny (h1 a ha_x)⟩

theorem strict_of_strict_sub {α : Type} {xs ys zs : List α}
    (h1 : StrictSubList xs ys) (h2 : SubList ys zs) : StrictSubList xs zs := by
  refine ⟨subList_trans h1.1 h2, ?_⟩
  rcases h1.2 with ⟨a, ha_y, ha_nx⟩
  exact ⟨a, h2 a ha_y, ha_nx⟩

theorem disjList_symm {α : Type} {xs ys : List α} (h : DisjList xs ys) : DisjList ys xs :=
  fun a hay hax => h a hax hay

theorem nodup_map_on {α β : Type} {f : α → β} {xs : List α} (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hxy : y = x := hinj y (List.mem_cons_of_mem x hy) x (by simp) hfy
    subst hxy
    exact hnd.1 hy

theorem nodup_finRange_local (k : Nat) : (List.finRange k).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  simp only [List.getElem_finRange] at heq
  have : i = j := congrArg Fin.val heq
  omega

theorem nodup_filter {α : Type} (p : α → Bool) {xs : List α} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    rw [List.nodup_cons] at h
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [List.filter_cons, hpx, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1

theorem filter_erase_length_le {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (hnd : xs.Nodup) : xs.length ≤ (xs.filter (fun x => decide (x ≠ a))).length + 1 := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hfil : tl.filter (fun y => decide (y ≠ x)) = tl := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro hyx
        exact hnd.1 (hyx ▸ hy)
      rw [hfil]
      simp
    · have hdec : decide (x ≠ a) = true := decide_eq_true hxa
      simp only [List.filter_cons, hdec, ↓reduceIte, List.length_cons]
      have := ih hnd.2
      omega

theorem nodup_length_le_of_subList {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : SubList xs ys) : xs.length ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x _ =>
      have := hsub x (by simp)
      simp at this
  | cons y tl ih =>
    have hnd' : (xs.filter (fun x => decide (x ≠ y))).Nodup := nodup_filter _ hnd
    have hsub' : SubList (xs.filter (fun x => decide (x ≠ y))) tl := by
      intro a ha
      have ⟨hmem, hne⟩ := List.mem_filter.mp ha
      simp only [decide_eq_true_eq] at hne
      rcases List.mem_cons.mp (hsub a hmem) with rfl | htl
      · exact absurd rfl hne
      · exact htl
    have hle := ih hnd' hsub'
    have hstep := filter_erase_length_le y xs hnd
    simp only [List.length_cons]
    omega

theorem nodup_length_lt_of_strictSubList {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hstrict : StrictSubList xs ys) : xs.length < ys.length := by
  rcases hstrict with ⟨hsub, a, hay, hanx⟩
  have hnd2 : (a :: xs).Nodup := List.nodup_cons.mpr ⟨hanx, hnd⟩
  have hsub2 : SubList (a :: xs) ys := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hay
    · exact hsub x hx'
  have := nodup_length_le_of_subList hnd2 hsub2
  simp only [List.length_cons] at this
  omega

/-- Pigeonhole on `Nat`: a duplicate-free list of naturals strictly below `N` has length `≤ N`. -/
theorem nodup_lt_length_le : ∀ (N : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, xs, _, hlt => by
    cases xs with
    | nil => simp
    | cons x _ =>
      have := hlt x (by simp)
      omega
  | N + 1, xs, hnd, hlt => by
    have hnd' : (xs.filter (fun x => decide (x ≠ N))).Nodup := nodup_filter _ hnd
    have hlt' : ∀ y ∈ xs.filter (fun x => decide (x ≠ N)), y < N := by
      intro y hy
      have ⟨hmem, hne⟩ := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hne
      have := hlt y hmem
      omega
    have ih := nodup_lt_length_le N (xs.filter (fun x => decide (x ≠ N))) hnd' hlt'
    have hstep := filter_erase_length_le N xs hnd
    omega

/-- Deduplicating a list preserving membership. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedup {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons a tl ih =>
    simp only [dedup]
    split
    · rename_i hmem
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ih.mp hmem
        · exact htl
    · simp only [List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    simp only [dedup]
    split
    · exact ih
    · rename_i hnot
      exact List.nodup_cons.mpr ⟨hnot, ih⟩

/-- Zero-based index of an element in a list. -/
def indexOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = a then 0 else indexOf a xs + 1

theorem indexOf_lt_length {α : Type} [DecidableEq α] {a : α} {xs : List α} (h : a ∈ xs) :
    indexOf a xs < xs.length := by
  induction xs with
  | nil => simp at h
  | cons x tl ih =>
    simp only [indexOf, List.length_cons]
    split
    · omega
    · rename_i hne
      rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl hne
      · have := ih htl; omega

theorem indexOf_inj {α : Type} [DecidableEq α] {a b : α} {xs : List α}
    (ha : a ∈ xs) (hb : b ∈ xs) (heq : indexOf a xs = indexOf b xs) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x tl ih =>
    simp only [indexOf] at heq
    by_cases hxa : x = a <;> by_cases hxb : x = b
    · exact hxa.symm.trans hxb
    · rw [if_pos hxa, if_neg hxb] at heq; omega
    · rw [if_neg hxa, if_pos hxb] at heq; omega
    · rw [if_neg hxa, if_neg hxb] at heq
      have ha' : a ∈ tl := by
        rcases List.mem_cons.mp ha with rfl | htl
        · exact absurd rfl hxa
        · exact htl
      have hb' : b ∈ tl := by
        rcases List.mem_cons.mp hb with rfl | htl
        · exact absurd rfl hxb
        · exact htl
      exact ih ha' hb' (Nat.succ.inj heq)

/-! ## 1. Epistemic partial-observation semantics (E1, E2, E3, H2) -/

def KnownDifferent {W H : Type} (worlds : W → Prop) (expected : W → H) (h : H) : Prop :=
  ∀ z, worlds z → expected z ≠ h

def KnownEqual {W H : Type} (worlds : W → Prop) (expected : W → H) (h : H) : Prop :=
  ∀ z, worlds z → expected z = h

def InImage {W H : Type} (worlds : W → Prop) (expected : W → H) (h : H) : Prop :=
  ∃ z, worlds z ∧ expected z = h

theorem knownDifferent_iff_not_inImage {W H : Type}
    (worlds : W → Prop) (expected : W → H) (h : H) :
    KnownDifferent worlds expected h ↔ ¬ InImage worlds expected h := by
  constructor
  · intro hd ⟨z, hz, heq⟩
    exact hd z hz heq
  · intro hn z hz heq
    exact hn ⟨z, hz, heq⟩

/-- E2 singleton characterization: with nonempty worlds, known equality holds iff the image
of `expected` is the singleton `{h}`. -/
theorem knownEqual_iff_singleton {W H : Type}
    (worlds : W → Prop) (expected : W → H) (h : H)
    (hne : ∃ z, worlds z) :
    KnownEqual worlds expected h ↔ (∀ y, InImage worlds expected y ↔ y = h) := by
  constructor
  · intro heq y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact heq z hz
    · rintro rfl
      rcases hne with ⟨z, hz⟩
      exact ⟨z, hz, heq z hz⟩
  · intro hsing z hz
    exact (hsing (expected z)).mp ⟨z, hz, rfl⟩

/-- E1/E2 certificate drift soundness: a current authority certificate fixing `h0` implies
definite mismatch whenever the observed digest `h` differs from `h0`. -/
theorem certificate_drift_sound {W A H : Type}
    (worlds : W → Prop) (expected : W → A → H)
    (obs : A → Option H) (a : A) (h h0 : H)
    (hauth : ∀ z, worlds z → expected z a = h0)
    (_ho : obs a = some h) (hne : h ≠ h0) :
    KnownDifferent worlds (fun z => expected z a) h := by
  intro z hz heq
  exact hne (heq.symm.trans (hauth z hz))

/-! H2 counterexample 1: two distinct chronological histories yield the exact same
unordered partial record store and disk digest, so no latest baseline is inferable. -/
section DisputedHistory

inductive Event where
  | runL1 (h : Nat)
  | runL2 (h : Nat)
  | setDisk (h : Nat)
  deriving DecidableEq

structure UnorderedSnap where
  disk : Option Nat
  recT : Option Nat
  recL1 : Option Nat
  recL2 : Option Nat
  deriving DecidableEq

def applyEvent (s : UnorderedSnap) : Event → UnorderedSnap
  | .runL1 h => { s with recL1 := some h }
  | .runL2 h => { s with recL2 := some h }
  | .setDisk h => { s with disk := some h }

def replayEvents (es : List Event) : UnorderedSnap :=
  es.foldl applyEvent ⟨none, none, none, none⟩

def latestConsumer : List Event → Option Nat
  | [] => none
  | .runL1 h :: tl => match latestConsumer tl with | some x => some x | none => some h
  | .runL2 h :: tl => match latestConsumer tl with | some x => some x | none => some h
  | .setDisk _ :: tl => latestConsumer tl

theorem disputed_consumer_history_indistinguishable :
    ∃ h1 h2 : List Event,
      replayEvents h1 = replayEvents h2 ∧
      (replayEvents h1).recT = none ∧
      (replayEvents h1).disk = some 2 ∧
      latestConsumer h1 ≠ latestConsumer h2 := by
  refine ⟨[.setDisk 1, .runL1 1, .setDisk 2, .runL2 2],
          [.setDisk 2, .runL2 2, .setDisk 1, .runL1 1, .setDisk 2], ?_⟩
  decide

end DisputedHistory

/-- H2 counterexample 2: repairing a missing generated artifact `a` by running its producer
overwrites an edited sibling `b` in the same output family. -/
theorem missing_member_edited_sibling :
    ∃ (outT : Bool → Bool) (disk recOut : Bool → Option Nat),
      outT false = true ∧ outT true = true ∧
      disk false = none ∧
      disk true = some 99 ∧ recOut true = some 1 ∧
      (∀ a, outT a = true → a = true → disk a ≠ recOut a) := by
  refine ⟨fun _ => true,
          fun a => if a then some 99 else none,
          fun _ => some 1,
          rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro a _ ha
  subst ha
  decide

/-- H2 counterexample 3: a consumer that accepts two distinct digests cannot certify that an
unwitnessed present artifact matches the selected generator's current output. -/
theorem consumer_pass_does_not_certify_lineage :
    ∃ (proverPass : Nat → Bool) (genExpected obs : Nat),
      proverPass genExpected = true ∧
      proverPass obs = true ∧
      obs ≠ genExpected :=
  ⟨fun _ => true, 1, 2, rfl, rfl, by decide⟩

/-- E3 impossibility: no fixed unconditional batch plan is both sound and hindsight-optimal
across two black-box worlds agreeing on all prior records under early cutoff. -/
theorem static_plan_not_hindsight_optimal :
    let optWorld := fun (cutoff : Bool) => if cutoff then 1 else 2
    let soundPlan := fun (batches : Nat) (cutoff : Bool) =>
      if cutoff then batches ≥ 1 else batches ≥ 2
    ∀ batches : Nat,
      (soundPlan batches true ∧ soundPlan batches false) →
      ∃ cutoff : Bool, batches > optWorld cutoff := by
  intro optWorld soundPlan batches ⟨_, h2⟩
  refine ⟨true, ?_⟩
  change batches ≥ 2 at h2
  change batches > 1
  omega

/-! ## 2. Partial-function tool-pin compatibility and cliques (S1) -/

abbrev Config (K V : Type) := K → Option V

def Compatible {K V : Type} (e f : Config K V) : Prop :=
  ∀ k v1 v2, e k = some v1 → f k = some v2 → v1 = v2

def Extends {K V : Type} (env : K → V) (e : Config K V) : Prop :=
  ∀ k v, e k = some v → env k = v

def Clique {C K V : Type} (cfg : C → Config K V) (B : List C) : Prop :=
  ∀ c ∈ B, ∀ d ∈ B, Compatible (cfg c) (cfg d)

/-- Merge a list of partial configurations left-to-right (first `some` wins). -/
def mergeConfigs {C K V : Type} (cfg : C → Config K V) : List C → Config K V
  | [] => fun _ => none
  | c :: cs => fun k =>
    match cfg c k with
    | some v => some v
    | none => mergeConfigs cfg cs k

theorem mergeConfigs_extends {C K V : Type} (cfg : C → Config K V) :
    ∀ (B : List C), Clique cfg B →
      ∀ c ∈ B, ∀ k v, cfg c k = some v → mergeConfigs cfg B k = some v
  | [], _, _, hc, _, _, _ => by simp at hc
  | b :: bs, hclq, c, hc, k, v, hck => by
    simp only [mergeConfigs]
    cases hbk : cfg b k with
    | some v0 =>
      have hcompat : Compatible (cfg b) (cfg c) := hclq b (by simp) c hc
      have heq : v0 = v := hcompat k v0 v hbk hck
      rw [heq]
    | none =>
      rcases List.mem_cons.mp hc with rfl | hmem
      · rw [hck] at hbk; cases hbk
      · have hclq' : Clique cfg bs := fun x hx y hy =>
          hclq x (List.mem_cons_of_mem b hx) y (List.mem_cons_of_mem b hy)
        exact mergeConfigs_extends cfg bs hclq' c hmem k v hck

/-- S1 constructive clique-extension equivalence: a finite batch admits a common total
environment iff it is pairwise compatible. -/
theorem clique_iff_env {C K V : Type} (v0 : V) (cfg : C → Config K V) (B : List C) :
    Clique cfg B ↔ ∃ env : K → V, ∀ c ∈ B, Extends env (cfg c) := by
  constructor
  · intro hclq
    refine ⟨fun k => (mergeConfigs cfg B k).getD v0, ?_⟩
    intro c hc k v hck
    have hm := mergeConfigs_extends cfg B hclq c hc k v hck
    simp [hm]
  · rintro ⟨env, henv⟩ c hc d hd k v1 v2 h1 h2
    have e1 := henv c hc k v1 h1
    have e2 := henv d hd k v2 h2
    exact e1.symm.trans e2

/-- Partial-function compatibility is not transitive. -/
theorem compatible_not_transitive :
    ∃ (e1 e2 e3 : Config Bool Nat),
      Compatible e1 e3 ∧ Compatible e2 e3 ∧ ¬ Compatible e1 e2 := by
  refine ⟨fun k => if k then some 1 else none,
          fun k => if k then some 2 else none,
          fun k => if k then none else some 7, ?_, ?_, ?_⟩
  · intro k v1 v2 h1 h2; cases k <;> simp at h1 h2
  · intro k v1 v2 h1 h2; cases k <;> simp at h1 h2
  · intro h
    have := h true 1 2 rfl rfl
    omega

/-- Greedy clique grouping ignoring DAG order can put a consumer before its producer. -/
theorem greedy_batching_violates_precedence :
    let cfg : Fin 4 → Config Bool Nat := fun i k =>
      match i.val, k with
      | 0, true => some 1   -- T1
      | 1, true => some 2   -- T2
      | 2, false => some 9  -- L1
      | 3, false => some 9  -- L2
      | _, _ => none
    let slot : Fin 4 → Nat := fun i => if i.val == 1 then 1 else 0
    (∀ i j : Fin 4, slot i = slot j → Compatible (cfg i) (cfg j)) ∧
    ¬ (slot ⟨1, by omega⟩ ≤ slot ⟨3, by omega⟩) := by
  refine ⟨?_, by decide⟩
  intro ⟨iv, hi⟩ ⟨jv, hj⟩ hs k v1 v2 h1 h2
  match iv, jv, k with
  | 0, 0, true => simp at h1 h2; omega
  | 0, 0, false => simp at h1
  | 0, 1, _ => simp at hs
  | 0, 2, true => simp at h2
  | 0, 2, false => simp at h1
  | 0, 3, true => simp at h2
  | 0, 3, false => simp at h1
  | 1, 0, _ => simp at hs
  | 1, 1, true => simp at h1 h2; omega
  | 1, 1, false => simp at h1
  | 1, 2, _ => simp at hs
  | 1, 3, _ => simp at hs
  | 2, 0, true => simp at h1
  | 2, 0, false => simp at h2
  | 2, 1, _ => simp at hs
  | 2, 2, true => simp at h1
  | 2, 2, false => simp at h1 h2; omega
  | 2, 3, true => simp at h1
  | 2, 3, false => simp at h1 h2; omega
  | 3, 0, true => simp at h1
  | 3, 0, false => simp at h2
  | 3, 1, _ => simp at hs
  | 3, 2, true => simp at h1
  | 3, 2, false => simp at h1 h2; omega
  | 3, 3, true => simp at h1
  | 3, 3, false => simp at h1 h2; omega
  | iv + 4, _, _ => omega
  | _, jv + 4, _ => omega

/-! ## 3. Scheduling: H4 refutations and exact two-layer isolation (S5, S6) -/

structure Schedule (C K V : Type) (S : List C) where
  count : Nat
  slot : C → Nat
  localOrder : C → Nat
  env : Nat → K → V
  writeEnabled : Nat → Bool
  bounded : ∀ c ∈ S, slot c < count

def MixedAdmissible {C K V : Type} (S : List C) (cfg : C → Config K V)
    (dep : C → C → Prop) (isWriter : C → Bool) (Q : Schedule C K V S) : Prop :=
  (∀ c ∈ S, Extends (Q.env (Q.slot c)) (cfg c)) ∧
  (∀ p ∈ S, ∀ c ∈ S, dep p c →
    Q.slot p < Q.slot c ∨ (Q.slot p = Q.slot c ∧ Q.localOrder p < Q.localOrder c)) ∧
  (∀ p ∈ S, isWriter p = true → Q.writeEnabled (Q.slot p) = true)

def IsolatedAdmissible {C K V : Type} (S : List C) (cfg : C → Config K V)
    (dep : C → C → Prop) (isWriter : C → Bool) (Q : Schedule C K V S) : Prop :=
  (∀ c ∈ S, Extends (Q.env (Q.slot c)) (cfg c)) ∧
  (∀ u ∈ S, ∀ v ∈ S, isWriter u = true → isWriter v = false → Q.slot u < Q.slot v) ∧
  (∀ u ∈ S, ∀ v ∈ S, dep u v → Q.slot u ≤ Q.slot v) ∧
  (∀ c ∈ S, Q.writeEnabled (Q.slot c) = isWriter c)

/-! H4 refutation 1: complete 2x2 cross-dependency on two disjoint axes.
`T1, T2` pin axis `true` to `0, 1`; `L1, L2` pin axis `false` to `0, 1`;
both `L1` and `L2` depend on both `T1` and `T2`. A size-2 compatible matching exists,
yet no 2-batch mixed schedule exists, 3 mixed batches suffice, and isolation needs 4. -/
section MatchingCounterexample

inductive Check4 where
  | T1 | T2 | L1 | L2
  deriving DecidableEq

def all4 : List Check4 := [.T1, .T2, .L1, .L2]

def cfg4 : Check4 → Config Bool Nat
  | .T1 => fun k => if k then some 0 else none
  | .T2 => fun k => if k then some 1 else none
  | .L1 => fun k => if k then none else some 0
  | .L2 => fun k => if k then none else some 1

def writer4 : Check4 → Bool
  | .T1 | .T2 => true
  | .L1 | .L2 => false

def dep4 (p c : Check4) : Prop :=
  writer4 p = true ∧ writer4 c = false

theorem matching_size_two_exists :
    Compatible (cfg4 .T1) (cfg4 .L1) ∧ Compatible (cfg4 .T2) (cfg4 .L2) := by
  constructor
  · intro k v1 v2 h1 h2; cases k <;> simp [cfg4] at h1 h2
  · intro k v1 v2 h1 h2; cases k <;> simp [cfg4] at h1 h2

private theorem diff_slot_of_incompat {C K V : Type} {S : List C} {cfg : C → Config K V}
    {Q : Schedule C K V S} (hext : ∀ c ∈ S, Extends (Q.env (Q.slot c)) (cfg c))
    {a b : C} (ha : a ∈ S) (hb : b ∈ S) (hinc : ¬ Compatible (cfg a) (cfg b)) :
    Q.slot a ≠ Q.slot b := by
  intro heq
  apply hinc
  intro k v1 v2 h1 h2
  have e1 := hext a ha k v1 h1
  have e2 := hext b hb k v2 h2
  rw [heq] at e1
  exact e1.symm.trans e2

theorem matching_cycle_no_two_batches :
    ¬ ∃ Q : Schedule Check4 Bool Nat all4,
      MixedAdmissible all4 cfg4 dep4 writer4 Q ∧ Q.count ≤ 2 := by
  rintro ⟨Q, ⟨hext, hdep, _⟩, hcnt⟩
  have hT_inc : ¬ Compatible (cfg4 .T1) (cfg4 .T2) := by
    intro h; have := h true 0 1 rfl rfl; omega
  have hL_inc : ¬ Compatible (cfg4 .L1) (cfg4 .L2) := by
    intro h; have := h false 0 1 rfl rfl; omega
  have hTne : Q.slot .T1 ≠ Q.slot .T2 :=
    diff_slot_of_incompat hext (by simp [all4]) (by simp [all4]) hT_inc
  have hLne : Q.slot .L1 ≠ Q.slot .L2 :=
    diff_slot_of_incompat hext (by simp [all4]) (by simp [all4]) hL_inc
  have bT1 : Q.slot .T1 < 2 := Nat.lt_of_lt_of_le (Q.bounded .T1 (by simp [all4])) hcnt
  have bT2 : Q.slot .T2 < 2 := Nat.lt_of_lt_of_le (Q.bounded .T2 (by simp [all4])) hcnt
  have bL1 : Q.slot .L1 < 2 := Nat.lt_of_lt_of_le (Q.bounded .L1 (by simp [all4])) hcnt
  have bL2 : Q.slot .L2 < 2 := Nat.lt_of_lt_of_le (Q.bounded .L2 (by simp [all4])) hcnt
  have le_of_dep : ∀ t l, writer4 t = true → writer4 l = false → Q.slot t ≤ Q.slot l := by
    intro t l ht hl
    have ht_in : t ∈ all4 := by cases t <;> simp [all4]
    have hl_in : l ∈ all4 := by cases l <;> simp [all4]
    rcases hdep t ht_in l hl_in ⟨ht, hl⟩ with hlt | ⟨heq, _⟩ <;> omega
  have d11 := le_of_dep .T1 .L1 rfl rfl
  have d12 := le_of_dep .T1 .L2 rfl rfl
  have d21 := le_of_dep .T2 .L1 rfl rfl
  have d22 := le_of_dep .T2 .L2 rfl rfl
  omega

theorem matching_cycle_three_mixed_batches :
    ∃ Q : Schedule Check4 Bool Nat all4,
      MixedAdmissible all4 cfg4 dep4 writer4 Q ∧ Q.count = 3 := by
  let Q : Schedule Check4 Bool Nat all4 :=
    { count := 3
      slot := fun c => match c with | .T1 => 0 | .T2 => 1 | .L1 => 1 | .L2 => 2
      localOrder := fun c => match c with | .T1 => 0 | .T2 => 0 | .L1 => 1 | .L2 => 1
      env := fun s k => match s, k with
        | 0, true => 0 | 0, false => 0
        | 1, true => 1 | 1, false => 0
        | _, true => 1 | _, false => 1
      writeEnabled := fun s => s != 2
      bounded := by intro c _; cases c <;> decide }
  refine ⟨Q, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro c _ k v h
    cases c <;> cases k <;> simp only [cfg4] at h <;> cases h <;> rfl
  · intro p _ c _ ⟨hp, hc⟩; cases p <;> cases c <;> simp_all [Q, writer4]
  · intro p _ hp; cases p <;> simp_all [Q, writer4]

theorem matching_cycle_isolated_needs_four :
    ∀ Q : Schedule Check4 Bool Nat all4,
      IsolatedAdmissible all4 cfg4 dep4 writer4 Q → 4 ≤ Q.count := by
  intro Q ⟨hext, hsep, _, _⟩
  have hTne : Q.slot .T1 ≠ Q.slot .T2 :=
    diff_slot_of_incompat hext (by simp [all4]) (by simp [all4]) (fun h => by
      have := h true 0 1 rfl rfl; omega)
  have hLne : Q.slot .L1 ≠ Q.slot .L2 :=
    diff_slot_of_incompat hext (by simp [all4]) (by simp [all4]) (fun h => by
      have := h false 0 1 rfl rfl; omega)
  have s11 := hsep .T1 (by simp [all4]) .L1 (by simp [all4]) rfl rfl
  have s12 := hsep .T1 (by simp [all4]) .L2 (by simp [all4]) rfl rfl
  have s21 := hsep .T2 (by simp [all4]) .L1 (by simp [all4]) rfl rfl
  have s22 := hsep .T2 (by simp [all4]) .L2 (by simp [all4]) rfl rfl
  have bL1 := Q.bounded .L1 (by simp [all4])
  have bL2 := Q.bounded .L2 (by simp [all4])
  omega

end MatchingCounterexample

/-! H4 refutation 2: unbounded 2x write-isolation gap (`k` mixed vs `2k` isolated). -/
section IsolationGap

abbrev PairCheck (k : Nat) := Bool × Fin k

def allPairs (k : Nat) : List (PairCheck k) :=
  (List.finRange k).map (fun i => (true, i)) ++ (List.finRange k).map (fun i => (false, i))

def pairCfg {k : Nat} (c : PairCheck k) : Config Bool Nat :=
  fun ax => if ax == c.1 then some c.2.val else none

def pairDep {k : Nat} (p c : PairCheck k) : Prop :=
  p.1 = true ∧ c.1 = false ∧ p.2 = c.2

theorem mem_allPairs {k : Nat} (c : PairCheck k) : c ∈ allPairs k := by
  rcases c with ⟨b, i⟩
  cases b
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · apply List.mem_append_left
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

theorem isolation_gap_two_x (k : Nat) :
    (∃ Q : Schedule (PairCheck k) Bool Nat (allPairs k),
      MixedAdmissible (allPairs k) pairCfg pairDep Prod.fst Q ∧ Q.count = k) ∧
    (∀ Q : Schedule (PairCheck k) Bool Nat (allPairs k),
      IsolatedAdmissible (allPairs k) pairCfg pairDep Prod.fst Q → 2 * k ≤ Q.count) := by
  constructor
  · let Q : Schedule (PairCheck k) Bool Nat (allPairs k) :=
      { count := k
        slot := fun c => c.2.val
        localOrder := fun c => if c.1 then 0 else 1
        env := fun s _ => s
        writeEnabled := fun _ => true
        bounded := fun c _ => c.2.isLt }
    refine ⟨Q, ⟨?_, ?_, ?_⟩, rfl⟩
    · intro c _ ax v h
      simp only [pairCfg] at h
      by_cases hax : (ax == c.1) = true
      · rw [if_pos hax] at h; cases h; rfl
      · rw [if_neg hax] at h; cases h
    · intro p _ c _ ⟨hp, hc, heq⟩
      right
      refine ⟨congrArg Fin.val heq, ?_⟩
      simp [Q, hp, hc]
    · intro _ _ _; rfl
  · intro Q ⟨hext, hsep, _, _⟩
    let slots := (allPairs k).map Q.slot
    have hnd : slots.Nodup := by
      have hpair_nd : (allPairs k).Nodup := by
        unfold allPairs
        rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · exact nodup_map_on (nodup_finRange_local k) (fun _ _ _ _ h => (Prod.mk.inj h).2)
        · exact nodup_map_on (nodup_finRange_local k) (fun _ _ _ _ h => (Prod.mk.inj h).2)
        · intro x hx y hy hxy
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
          cases hxy
      exact nodup_map_on hpair_nd (by
        intro a ha b hb hslot
        rcases a with ⟨ba, ia⟩
        rcases b with ⟨bb, ib⟩
        cases ba <;> cases bb
        · have heq_val : ia.val = ib.val := by
            have e1 := hext (false, ia) ha false ia.val (by simp [pairCfg])
            have e2 := hext (false, ib) hb false ib.val (by simp [pairCfg])
            rw [hslot] at e1
            exact e1.symm.trans e2
          exact congrArg (false, ·) (Fin.ext heq_val)
        · have := hsep (true, ib) hb (false, ia) ha rfl rfl
          omega
        · have := hsep (true, ia) ha (false, ib) hb rfl rfl
          omega
        · have heq_val : ia.val = ib.val := by
            have e1 := hext (true, ia) ha true ia.val (by simp [pairCfg])
            have e2 := hext (true, ib) hb true ib.val (by simp [pairCfg])
            rw [hslot] at e1
            exact e1.symm.trans e2
          exact congrArg (true, ·) (Fin.ext heq_val))
    have hlt : ∀ s ∈ slots, s < Q.count := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
      exact Q.bounded c hc
    have hlen := nodup_lt_length_le Q.count slots hnd hlt
    have hcard : slots.length = 2 * k := by
      simp [slots, allPairs]
      omega
    omega

end IsolationGap

/-! S6 exact optimality theorem: for a uniform-domain two-layer DAG under strict write
isolation, the minimum batch count equals `|active writer classes| + |active reader classes|`. -/
section TwoLayerIsolation

structure IsolatedTwoLayer (C K V : Type) where
  selected : List C
  writer : C → Bool
  cfg : C → Config K V
  edge : C → C → Prop
  tclass : C → Nat
  rclass : C → Nat
  twoLayer : ∀ u ∈ selected, ∀ v ∈ selected, edge u v →
    writer u = true ∧ writer v = false
  tEquiv : ∀ u ∈ selected, ∀ v ∈ selected,
    writer u = true → writer v = true →
      (Compatible (cfg u) (cfg v) ↔ tclass u = tclass v)
  rEquiv : ∀ u ∈ selected, ∀ v ∈ selected,
    writer u = false → writer v = false →
      (Compatible (cfg u) (cfg v) ↔ rclass u = rclass v)

def activeTClasses {C K V : Type} (I : IsolatedTwoLayer C K V) : List Nat :=
  dedup ((I.selected.filter (fun c => I.writer c)).map I.tclass)

def activeRClasses {C K V : Type} (I : IsolatedTwoLayer C K V) : List Nat :=
  dedup ((I.selected.filter (fun c => !I.writer c)).map I.rclass)

private theorem exists_rep_of_mem_map {α β : Type} {f : α → β} {xs : List α} {y : β}
    (h : y ∈ xs.map f) : ∃ x ∈ xs, f x = y :=
  List.mem_map.mp h

/-- Lower bound: every isolated-admissible schedule needs at least `kT + kL` batches. -/
theorem isolated_two_layer_lb {C K V : Type} (I : IsolatedTwoLayer C K V)
    (Q : Schedule C K V I.selected)
    (hadm : IsolatedAdmissible I.selected I.cfg I.edge I.writer Q) :
    (activeTClasses I).length + (activeRClasses I).length ≤ Q.count := by
  rcases hadm with ⟨hext, hsep, _, _⟩
  let tcs := activeTClasses I
  let rcs := activeRClasses I
  -- Collect one representative per active class by picking the first match in `selected`.
  let pickT (tc : Nat) : Option C :=
    I.selected.find? (fun c => I.writer c && decide (I.tclass c = tc))
  let pickR (rc : Nat) : Option C :=
    I.selected.find? (fun c => !I.writer c && decide (I.rclass c = rc))
  have hpickT : ∀ tc ∈ tcs, ∃ c, pickT tc = some c ∧ c ∈ I.selected ∧ I.writer c = true ∧ I.tclass c = tc := by
    intro tc htc
    have hmem : tc ∈ (I.selected.filter (fun c => I.writer c)).map I.tclass := (mem_dedup tc _).mp htc
    rcases List.mem_map.mp hmem with ⟨c0, hc0_f, hc0_t⟩
    have ⟨hc0_s, hc0_w⟩ := List.mem_filter.mp hc0_f
    cases hfind : pickT tc with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind c0 hc0_s
      simp [hc0_w, hc0_t] at hfalse
    | some c =>
      have hpred := List.find?_some hfind
      have hcin := List.mem_of_find?_eq_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      exact ⟨c, rfl, hcin, hpred.1, hpred.2⟩
  have hpickR : ∀ rc ∈ rcs, ∃ c, pickR rc = some c ∧ c ∈ I.selected ∧ I.writer c = false ∧ I.rclass c = rc := by
    intro rc hrc
    have hmem : rc ∈ (I.selected.filter (fun c => !I.writer c)).map I.rclass := (mem_dedup rc _).mp hrc
    rcases List.mem_map.mp hmem with ⟨c0, hc0_f, hc0_r⟩
    have ⟨hc0_s, hc0_w⟩ := List.mem_filter.mp hc0_f
    cases hfind : pickR rc with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind c0 hc0_s
      simp [hc0_w, hc0_r] at hfalse
    | some c =>
      have hpred := List.find?_some hfind
      have hcin := List.mem_of_find?_eq_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpred
      exact ⟨c, rfl, hcin, hpred.1, hpred.2⟩
  let slotT (tc : Nat) : Nat := match pickT tc with | some c => Q.slot c | none => 0
  let slotR (rc : Nat) : Nat := match pickR rc with | some c => Q.slot c | none => 0
  let allSlots : List Nat := tcs.map slotT ++ rcs.map slotR
  have hnd : allSlots.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_on (nodup_dedup _) (by
        intro a ha b hb hseq
        rcases hpickT a ha with ⟨ca, hpa, hca_s, hca_w, hca_t⟩
        rcases hpickT b hb with ⟨cb, hpb, hcb_s, hcb_w, hcb_t⟩
        simp only [slotT, hpa, hpb] at hseq
        have hcomp : Compatible (I.cfg ca) (I.cfg cb) := by
          intro k v1 v2 h1 h2
          have e1 := hext ca hca_s k v1 h1
          have e2 := hext cb hcb_s k v2 h2
          rw [hseq] at e1
          exact e1.symm.trans e2
        have := (I.tEquiv ca hca_s cb hcb_s hca_w hcb_w).mp hcomp
        omega)
    · exact nodup_map_on (nodup_dedup _) (by
        intro a ha b hb hseq
        rcases hpickR a ha with ⟨ca, hpa, hca_s, hca_w, hca_r⟩
        rcases hpickR b hb with ⟨cb, hpb, hcb_s, hcb_w, hcb_r⟩
        simp only [slotR, hpa, hpb] at hseq
        have hcomp : Compatible (I.cfg ca) (I.cfg cb) := by
          intro k v1 v2 h1 h2
          have e1 := hext ca hca_s k v1 h1
          have e2 := hext cb hcb_s k v2 h2
          rw [hseq] at e1
          exact e1.symm.trans e2
        have := (I.rEquiv ca hca_s cb hcb_s hca_w hcb_w).mp hcomp
        omega)
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨tc, htc, rfl⟩
      rcases List.mem_map.mp hy with ⟨rc, hrc, rfl⟩
      rcases hpickT tc htc with ⟨ct, hpt, hct_s, hct_w, _⟩
      rcases hpickR rc hrc with ⟨cr, hpr, hcr_s, hcr_w, _⟩
      simp only [slotT, slotR, hpt, hpr] at hxy
      have := hsep ct hct_s cr hcr_s hct_w hcr_w
      omega
  have hlt : ∀ s ∈ allSlots, s < Q.count := by
    intro s hs
    rcases List.mem_append.mp hs with hL | hR
    · rcases List.mem_map.mp hL with ⟨tc, htc, rfl⟩
      rcases hpickT tc htc with ⟨ct, hpt, hct_s, _, _⟩
      simp only [slotT, hpt]
      exact Q.bounded ct hct_s
    · rcases List.mem_map.mp hR with ⟨rc, hrc, rfl⟩
      rcases hpickR rc hrc with ⟨cr, hpr, hcr_s, _, _⟩
      simp only [slotR, hpr]
      exact Q.bounded cr hcr_s
  have hlen := nodup_lt_length_le Q.count allSlots hnd hlt
  simpa [allSlots] using hlen

/-- Constructive attainment and exact optimality for uniform two-layer write isolation (S6). -/
theorem isolated_two_layer_optimal {C K V : Type} (v0 : V) (I : IsolatedTwoLayer C K V) :
    ∃ Q : Schedule C K V I.selected,
      IsolatedAdmissible I.selected I.cfg I.edge I.writer Q ∧
      Q.count = (activeTClasses I).length + (activeRClasses I).length ∧
      (∀ Q', IsolatedAdmissible I.selected I.cfg I.edge I.writer Q' → Q.count ≤ Q'.count) := by
  let tcs := activeTClasses I
  let rcs := activeRClasses I
  let slotFn (c : C) : Nat :=
    if I.writer c then indexOf (I.tclass c) tcs
    else tcs.length + indexOf (I.rclass c) rcs
  let bucket (s : Nat) : List C :=
    I.selected.filter (fun c => decide (slotFn c = s))
  have hclq : ∀ s, Clique I.cfg (bucket s) := by
    intro s c hc d hd
    have ⟨hc_s, hc_sl⟩ := List.mem_filter.mp hc
    have ⟨hd_s, hd_sl⟩ := List.mem_filter.mp hd
    simp only [decide_eq_true_eq] at hc_sl hd_sl
    have htc_mem : ∀ x ∈ I.selected, I.writer x = true → I.tclass x ∈ tcs := by
      intro x hx hw
      exact (mem_dedup _ _).mpr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hw⟩, rfl⟩)
    have hrc_mem : ∀ x ∈ I.selected, I.writer x = false → I.rclass x ∈ rcs := by
      intro x hx hw
      exact (mem_dedup _ _).mpr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hw]⟩, rfl⟩)
    cases hcw : I.writer c <;> cases hdw : I.writer d
    · simp only [slotFn, hcw, hdw, Bool.false_eq_true, ↓reduceIte] at hc_sl hd_sl
      have hidx : indexOf (I.rclass c) rcs = indexOf (I.rclass d) rcs := by omega
      have hreq := indexOf_inj (hrc_mem c hc_s hcw) (hrc_mem d hd_s hdw) hidx
      exact (I.rEquiv c hc_s d hd_s hcw hdw).mpr hreq
    · simp only [slotFn, hcw, hdw, Bool.false_eq_true, ↓reduceIte] at hc_sl hd_sl
      have := indexOf_lt_length (htc_mem d hd_s hdw)
      omega
    · simp only [slotFn, hcw, hdw, Bool.false_eq_true, ↓reduceIte] at hc_sl hd_sl
      have := indexOf_lt_length (htc_mem c hc_s hcw)
      omega
    · simp only [slotFn, hcw, hdw, ↓reduceIte] at hc_sl hd_sl
      have hidx : indexOf (I.tclass c) tcs = indexOf (I.tclass d) tcs := by omega
      have hteq := indexOf_inj (htc_mem c hc_s hcw) (htc_mem d hd_s hdw) hidx
      exact (I.tEquiv c hc_s d hd_s hcw hdw).mpr hteq
  let Q : Schedule C K V I.selected :=
    { count := tcs.length + rcs.length
      slot := slotFn
      localOrder := fun _ => 0
      env := fun s k => (mergeConfigs I.cfg (bucket s) k).getD v0
      writeEnabled := fun s => decide (s < tcs.length)
      bounded := by
        intro c hc
        simp only [slotFn]
        cases hw : I.writer c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hm : I.rclass c ∈ rcs :=
            (mem_dedup _ _).mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hw]⟩, rfl⟩)
          have := indexOf_lt_length hm
          omega
        · simp only [↓reduceIte]
          have hm : I.tclass c ∈ tcs :=
            (mem_dedup _ _).mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hw⟩, rfl⟩)
          have := indexOf_lt_length hm
          omega }
  have hadm : IsolatedAdmissible I.selected I.cfg I.edge I.writer Q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc k v hck
      have hcin : c ∈ bucket (slotFn c) := List.mem_filter.mpr ⟨hc, by simp⟩
      have hm := mergeConfigs_extends I.cfg (bucket (slotFn c)) (hclq (slotFn c)) c hcin k v hck
      simp [Q, hm]
    · intro u hu v _ hwu hwv
      simp only [Q, slotFn, hwu, hwv, Bool.false_eq_true, ↓reduceIte]
      have hm : I.tclass u ∈ tcs :=
        (mem_dedup _ _).mpr (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hwu⟩, rfl⟩)
      have := indexOf_lt_length hm
      omega
    · intro u hu v hv hedge
      have ⟨hwu, hwv⟩ := I.twoLayer u hu v hv hedge
      simp only [Q, slotFn, hwu, hwv, Bool.false_eq_true, ↓reduceIte]
      have hm : I.tclass u ∈ tcs :=
        (mem_dedup _ _).mpr (List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, hwu⟩, rfl⟩)
      have := indexOf_lt_length hm
      omega
    · intro c hc
      simp only [Q, slotFn]
      by_cases hw : I.writer c = true
      · simp only [hw, ↓reduceIte]
        have hm : I.tclass c ∈ tcs :=
          (mem_dedup _ _).mpr (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, hw⟩, rfl⟩)
        have hlt := indexOf_lt_length hm
        simp [hlt]
      · have hwf : I.writer c = false := by cases h : I.writer c <;> simp_all
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        omega
  refine ⟨Q, hadm, rfl, fun Q' hQ' => isolated_two_layer_lb I Q' hQ'⟩

end TwoLayerIsolation

/-! ## 4. Pin-union preflight (H5, N2) and execution/retention invariants (N1, N4) -/

/-- H5 refutation: checking pins on check 1 of a compatible batch does not prevent a later
check with a disjoint axis from aborting after check 1 writes. -/
theorem first_check_pin_insufficient :
    let cfgT : Config Bool Nat := fun k => if k then some 1 else none
    let cfgL : Config Bool Nat := fun k => if k then none else some 1
    let ambient : Bool → Nat := fun k => if k then 1 else 2
    Compatible cfgT cfgL ∧ Extends ambient cfgT ∧ ¬ Extends ambient cfgL := by
  refine ⟨?_, ?_, ?_⟩
  · intro k v1 v2 h1 h2; cases k <;> simp at h1 h2
  · intro k v h; cases k <;> simp_all
  · intro h
    have h2 : (2 : Nat) = 1 := h false 1 rfl
    omega

/-- N2 sufficiency: validating the merged pin union `mergeConfigs cfg B` before the first write
of a compatible batch `B` guarantees every check in `B` passes its pin test. -/
theorem preflight_union_prevents_midbatch_pin_abort {C K V : Type}
    (cfg : C → Config K V) (B : List C) (env : K → V)
    (hclq : Clique cfg B)
    (hpre : Extends env (mergeConfigs cfg B)) :
    ∀ c ∈ B, Extends env (cfg c) := by
  intro c hc k v hck
  exact hpre k v (mergeConfigs_extends cfg B hclq c hc k v hck)

/-! Concrete execution and append-only retention model (discharging N1 and N4). -/
section ExecutionAndRetention

inductive Outcome where
  | pass | fail | refused
  deriving DecidableEq

structure Record (A H G : Type) where
  definition : H
  inputs : A → Option H
  outputs : A → Option H
  outcome : Outcome
  graph : Option G

structure LedgerState (A C H G : Type) where
  disk : A → Option H
  records : C → Option (Record A H G)
  retainedGraphs : Record A H G → Prop

structure ExecManifest (A C K V : Type) where
  input : C → A → Prop
  output : C → A → Prop
  cfg : C → Config K V

def RecordCurrent {A C K V H G : Type}
    (M : ExecManifest A C K V) (definition : C → H) (needsGraph : C → Prop)
    (s : LedgerState A C H G) (c : C) : Prop :=
  ∃ r, s.records c = some r ∧
    r.definition = definition c ∧ r.outcome = .pass ∧
    (∀ a, M.input c a → r.inputs a = s.disk a ∧ s.disk a ≠ none) ∧
    (∀ a, M.output c a → r.outputs a = s.disk a ∧ s.disk a ≠ none) ∧
    (needsGraph c → ∃ g, r.graph = some g)

structure SuccessfulStep {A C K V H G : Type}
    (M : ExecManifest A C K V) (definition : C → H) (needsGraph : C → Prop)
    (approved : C → A → Option H → Prop)
    (env : K → V) (writeEnabled : Bool) (c : C)
    (before after : LedgerState A C H G) : Prop where
  pins : Extends env (M.cfg c)
  capability : (∃ a, M.output c a) → writeEnabled = true
  inputPresent : ∀ a, M.input c a → before.disk a ≠ none
  gate : ∀ a, M.output c a → approved c a (before.disk a)
  diskFrame : ∀ a, ¬ M.output c a → after.disk a = before.disk a
  outputsPresent : ∀ a, M.output c a → after.disk a ≠ none
  currentRecord : RecordCurrent M definition needsGraph after c
  recordFrame : ∀ d, d ≠ c → after.records d = before.records d
  retain : ∀ r, before.retainedGraphs r → after.retainedGraphs r
  archiveOld : ∀ r, before.records c = some r → r.graph.isSome = true →
    after.retainedGraphs r

private theorem recordCurrent_preserved_suffix {A C K V H G : Type}
    (M : ExecManifest A C K V) (definition : C → H) (needsGraph : C → Prop)
    (approved : C → A → Option H → Prop)
    {n : Nat} (check : Fin n → C) (env : Fin n → K → V) (writeEnabled : Fin n → Bool)
    (state : Fin (n + 1) → LedgerState A C H G)
    (hinj : ∀ i j : Fin n, check i = check j → i = j)
    (hsteps : ∀ i : Fin n, SuccessfulStep M definition needsGraph approved
      (env i) (writeEnabled i) (check i) (state i.castSucc) (state i.succ))
    (hnonint : ∀ i j : Fin n, i.val < j.val →
      ∀ a, M.output (check j) a → ¬ (M.input (check i) a ∨ M.output (check i) a))
    (i : Fin n) :
    ∀ (k : Nat) (hk : i.val + 1 + k ≤ n),
      RecordCurrent M definition needsGraph (state ⟨i.val + 1 + k, by omega⟩) (check i) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact (hsteps i).currentRecord
  | succ k ih =>
    intro hk
    let prevIdx : Fin (n + 1) := ⟨i.val + 1 + k, by omega⟩
    let j : Fin n := ⟨i.val + 1 + k, by omega⟩
    have hprev := ih (by omega)
    have hstep := hsteps j
    have hij_lt : i.val < j.val := by simp [j]; omega
    have hne : check i ≠ check j := by
      intro heq
      have := hinj i j heq
      have : i.val = j.val := congrArg Fin.val this
      omega
    rcases hprev with ⟨r, hrec, hdef, hout, hinp, houtp, hgr⟩
    refine ⟨r, ?_, hdef, hout, ?_, ?_, hgr⟩
    · have hf := hstep.recordFrame (check i) hne
      have hidx : (⟨i.val + 1 + (k + 1), by omega⟩ : Fin (n + 1)) = j.succ := by
        apply Fin.ext; simp [j, Fin.succ]; omega
      have hidx0 : prevIdx = j.castSucc := by
        apply Fin.ext; simp [j, prevIdx, Fin.castSucc]
      rw [hidx, hf, ← hidx0]
      exact hrec
    · intro a ha
      have hno : ¬ M.output (check j) a := fun ho => hnonint i j hij_lt a ho (Or.inl ha)
      have hdf := hstep.diskFrame a hno
      have hd : (state ⟨i.val + 1 + (k + 1), by omega⟩).disk a = (state prevIdx).disk a := by
        simpa [j, prevIdx, Fin.castSucc, Fin.succ, Nat.add_assoc] using hdf
      rw [hd]
      exact hinp a ha
    · intro a ha
      have hno : ¬ M.output (check j) a := fun ho => hnonint i j hij_lt a ho (Or.inr ha)
      have hdf := hstep.diskFrame a hno
      have hd : (state ⟨i.val + 1 + (k + 1), by omega⟩).disk a = (state prevIdx).disk a := by
        simpa [j, prevIdx, Fin.castSucc, Fin.succ, Nat.add_assoc] using hdf
      rw [hd]
      exact houtp a ha

/-- N1 concrete execution soundness: every check in a non-interfering sequence of successful
steps remains current in the final ledger state. -/
theorem final_records_current {A C K V H G : Type}
    (M : ExecManifest A C K V) (definition : C → H) (needsGraph : C → Prop)
    (approved : C → A → Option H → Prop)
    {n : Nat} (check : Fin n → C) (env : Fin n → K → V) (writeEnabled : Fin n → Bool)
    (state : Fin (n + 1) → LedgerState A C H G)
    (hinj : ∀ i j : Fin n, check i = check j → i = j)
    (hsteps : ∀ i : Fin n, SuccessfulStep M definition needsGraph approved
      (env i) (writeEnabled i) (check i) (state i.castSucc) (state i.succ))
    (hnonint : ∀ i j : Fin n, i.val < j.val →
      ∀ a, M.output (check j) a → ¬ (M.input (check i) a ∨ M.output (check i) a)) :
    ∀ i : Fin n, RecordCurrent M definition needsGraph (state (Fin.last n)) (check i) := by
  intro i
  have h := recordCurrent_preserved_suffix M definition needsGraph approved check env writeEnabled
    state hinj hsteps hnonint i (n - (i.val + 1)) (by omega)
  have hfin : (⟨i.val + 1 + (n - (i.val + 1)), by omega⟩ : Fin (n + 1)) = Fin.last n := by
    apply Fin.ext
    simp [Fin.last]
    omega
  rw [← hfin]
  exact h

/-- N4 unconditional graph retention: monotone append-only retention preserves every archived
passing graph across arbitrary passing, failing, refused, or misordered steps. -/
theorem historic_graphs_preserved {A C H G : Type} :
    ∀ (n : Nat) (state : Fin (n + 1) → LedgerState A C H G),
      (∀ i : Fin n, ∀ r, (state i.castSucc).retainedGraphs r → (state i.succ).retainedGraphs r) →
      ∀ r, (state 0).retainedGraphs r → (state (Fin.last n)).retainedGraphs r
  | 0, _, _, _, hr => hr
  | n + 1, state, hmono, r, hr => by
    let prefixState : Fin (n + 1) → LedgerState A C H G := fun i => state i.castSucc
    have hpre := historic_graphs_preserved n prefixState
      (fun i x hx => hmono i.castSucc x hx) r hr
    exact hmono (Fin.last n) r hpre

end ExecutionAndRetention

/-! ## 5. Producer selection: collisions (P1), coupling (P5), and Laminar DP (P3) -/

/-- P1 outside-demand collision counterexample: `out(p) = {0, 1}`, `out(q) = {1, 2}`,
demand `G = {0, 2}`. Disjoint on `G`, yet globally infeasible due to write collision on `1`. -/
theorem outside_demand_conflict_infeasible :
    let out : Bool → List Nat := fun p => if p then [0, 1] else [1, 2]
    let demand : List Nat := [0, 2]
    (∀ a ∈ demand, ∀ p q, a ∈ out p → a ∈ out q → p = q) ∧
    ¬ ∃ P : List Bool,
      (∀ a ∈ demand, ∃ p ∈ P, a ∈ out p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → DisjList (out p) (out q)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨P, hcov, hdisj⟩
  rcases hcov 0 (by simp) with ⟨p, hp, hp0⟩
  rcases hcov 2 (by simp) with ⟨q, hq, hq2⟩
  cases p <;> cases q <;> simp at hp0 hq2
  have := hdisj true hp false hq (by decide) 1 (by simp)
  simp at this

/-- P5 environment-coupling counterexample: three disjoint singleton families corresponding to
the edges of triangle `K_3`; every pair of independent choices is conflict-free, yet no
conflict-free choice uses only 1 environment (vertex cover number of `K_3` is 2). -/
theorem disjoint_singleton_env_coupling :
    let edgeEndpoints : Fin 3 → Fin 3 × Fin 3 := fun e =>
      match e.val with
      | 0 => (⟨0, by omega⟩, ⟨1, by omega⟩)
      | 1 => (⟨1, by omega⟩, ⟨2, by omega⟩)
      | _ => (⟨2, by omega⟩, ⟨0, by omega⟩)
    ¬ ∃ (env : Fin 3) (pick : Fin 3 → Fin 3),
      (∀ e : Fin 3, pick e = (edgeEndpoints e).1 ∨ pick e = (edgeEndpoints e).2) ∧
      (∀ e : Fin 3, pick e = env) := by
  intro edgeEndpoints
  rintro ⟨env, pick, hmem, hall⟩
  have h0 := hmem ⟨0, by omega⟩
  have h1 := hmem ⟨1, by omega⟩
  have h2 := hmem ⟨2, by omega⟩
  rw [hall ⟨0, by omega⟩] at h0
  rw [hall ⟨1, by omega⟩] at h1
  rw [hall ⟨2, by omega⟩] at h2
  rcases env with ⟨ev, hev⟩
  match ev with
  | 0 => simp [edgeEndpoints] at h1
  | 1 => simp [edgeEndpoints] at h2
  | 2 => simp [edgeEndpoints] at h0
  | ev + 3 => omega

/-! P3 exact inclusion-forest dynamic programming optimality for genuine laminar families. -/
section LaminarDP

/-- Extended natural addition (`none` represents `+∞`). -/
def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Extended natural minimum (`none` is top). -/
def optMin : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Extended natural `≤` (`none` is top). -/
def optLe : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Sum of extended natural weights over a list. -/
def optSum {α : Type} (xs : List α) (f : α → Option Nat) : Option Nat :=
  xs.foldr (fun x acc => optAdd (f x) acc) (some 0)

theorem optLe_refl (x : Option Nat) : optLe x x := by
  cases x <;> simp [optLe]

theorem optLe_trans {x y z : Option Nat} (h1 : optLe x y) (h2 : optLe y z) : optLe x z := by
  cases x <;> cases y <;> cases z <;> simp [optLe] at h1 h2 ⊢
  omega

theorem optLe_min_left (x y : Option Nat) : optLe (optMin x y) x := by
  cases x <;> cases y <;> simp [optMin, optLe]
  exact Nat.min_le_left _ _

theorem optLe_min_right (x y : Option Nat) : optLe (optMin x y) y := by
  cases x <;> cases y <;> simp [optMin, optLe]
  exact Nat.min_le_right _ _

theorem optAdd_le_optAdd {a b c d : Option Nat}
    (h1 : optLe a c) (h2 : optLe b d) : optLe (optAdd a b) (optAdd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [optAdd, optLe] at h1 h2 ⊢
  omega

theorem optAdd_assoc (a b c : Option Nat) :
    optAdd (optAdd a b) c = optAdd a (optAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [optAdd, Nat.add_assoc]

theorem optAdd_zero_right (a : Option Nat) : optAdd a (some 0) = a := by
  cases a <;> simp [optAdd]

theorem optAdd_zero_left (a : Option Nat) : optAdd (some 0) a = a := by
  cases a <;> simp [optAdd]

theorem optAdd_comm (a b : Option Nat) : optAdd a b = optAdd b a := by
  cases a <;> cases b <;> simp [optAdd, Nat.add_comm]

theorem optSum_nil {α : Type} (f : α → Option Nat) : optSum [] f = some 0 := rfl

theorem optSum_cons {α : Type} (x : α) (xs : List α) (f : α → Option Nat) :
    optSum (x :: xs) f = optAdd (f x) (optSum xs f) := rfl

theorem optSum_append {α : Type} (xs ys : List α) (f : α → Option Nat) :
    optSum (xs ++ ys) f = optAdd (optSum xs f) (optSum ys f) := by
  induction xs with
  | nil => simp [optSum_nil, optAdd_zero_left]
  | cons x tl ih =>
    simp only [List.cons_append, optSum_cons, ih, optAdd_assoc]

theorem optSum_singleton {α : Type} (x : α) (f : α → Option Nat) :
    optSum [x] f = f x := by
  simp [optSum_cons, optSum_nil, optAdd_zero_right]

theorem optSum_isSome_iff {α : Type} (xs : List α) (f : α → Option Nat) :
    (∃ k, optSum xs f = some k) ↔ (∀ x ∈ xs, f x ≠ none) := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ hx; simp at hx
    · intro _; exact ⟨0, rfl⟩
  | cons x tl ih =>
    simp only [optSum_cons]
    constructor
    · rintro ⟨k, hk⟩ y hy
      cases hfx : f x with
      | none => simp [hfx, optAdd] at hk
      | some a =>
        cases htl : optSum tl f with
        | none => simp [hfx, htl, optAdd] at hk
        | some b =>
          rcases List.mem_cons.mp hy with rfl | hytl
          · simp [hfx]
          · exact (ih.mp ⟨b, htl⟩) y hytl
    · intro hall
      have hfx : f x ≠ none := hall x (by simp)
      cases hfx_eq : f x with
      | none => exact absurd hfx_eq hfx
      | some a =>
        obtain ⟨b, hb⟩ := ih.mpr (fun y hy => hall y (List.mem_cons_of_mem x hy))
        exact ⟨a + b, by simp [hb, optAdd]⟩

theorem optSum_le_of_pointwise {α : Type} (xs : List α) (f g : α → Option Nat)
    (h : ∀ x ∈ xs, optLe (f x) (g x)) :
    optLe (optSum xs f) (optSum xs g) := by
  induction xs with
  | nil => simp [optSum_nil, optLe]
  | cons x tl ih =>
    simp only [optSum_cons]
    exact optAdd_le_optAdd (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem optSum_filter_le {α : Type} (xs : List α) (p : α → Bool) (f : α → Option Nat)
    (hfin : ∀ x ∈ xs, f x ≠ none) :
    optLe (optSum (xs.filter p) f) (optSum xs f) := by
  induction xs with
  | nil => simp [optSum_nil, optLe]
  | cons x tl ih =>
    have hfx : f x ≠ none := hfin x (by simp)
    have htl : ∀ y ∈ tl, f y ≠ none := fun y hy => hfin y (List.mem_cons_of_mem x hy)
    have ih' := ih htl
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, optSum_cons]
      cases hfx_eq : f x with
      | none => exact absurd hfx_eq hfx
      | some a =>
        cases hs1 : optSum (tl.filter p) f with
        | none =>
          have hfin1 : ∀ y ∈ tl.filter p, f y ≠ none := fun y hy => htl y (List.mem_filter.mp hy).1
          obtain ⟨k, hk⟩ := (optSum_isSome_iff _ _).mpr hfin1
          rw [hk] at hs1; cases hs1
        | some b1 =>
          cases hs2 : optSum tl f with
          | none => simp [optAdd, optLe]
          | some b2 =>
            rw [hs1, hs2] at ih'
            simp only [optLe] at ih'
            simp only [optAdd, optLe]
            omega
    · simp only [List.filter_cons, hpx, ↓reduceIte, optSum_cons]
      exact optAdd_le_optAdd (optLe_refl _) ih'

theorem optSum_disjoint_union_le {α β : Type} [DecidableEq α]
    (buckets : List β) (P : List α) (inBucket : β → α → Bool) (w : α → Option Nat)
    (hfin : ∀ p ∈ P, w p ≠ none)
    (hdisj : ∀ b1 ∈ buckets, ∀ b2 ∈ buckets, b1 ≠ b2 →
      ∀ p ∈ P, inBucket b1 p = true → inBucket b2 p = false)
    (hbnd : buckets.Nodup) :
    optLe (optSum buckets (fun b => optSum (P.filter (inBucket b)) w)) (optSum P w) := by
  induction buckets generalizing P with
  | nil =>
    obtain ⟨k, hk⟩ := (optSum_isSome_iff P w).mpr hfin
    rw [optSum_nil, hk]
    simp [optLe]
  | cons b bs ih =>
    rw [List.nodup_cons] at hbnd
    let P_b := P.filter (inBucket b)
    let P_rest := P.filter (fun p => !inBucket b p)
    have hsplit : optSum P w = optAdd (optSum P_b w) (optSum P_rest w) := by
      clear ih hdisj hbnd hfin
      induction P with
      | nil => simp [P_b, P_rest, optSum_nil, optAdd]
      | cons p tl ihP =>
        change optAdd (w p) (optSum tl w) =
          optAdd (optSum ((p :: tl).filter (inBucket b)) w)
                 (optSum ((p :: tl).filter (fun q => !inBucket b q)) w)
        cases hbp : inBucket b p
        · simp only [List.filter_cons, hbp, Bool.false_eq_true, Bool.not_false, ↓reduceIte, optSum_cons]
          rw [ihP, ← optAdd_assoc, optAdd_comm (w p), optAdd_assoc]
        · simp only [List.filter_cons, hbp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, optSum_cons]
          rw [ihP, ← optAdd_assoc]
    have hfin_rest : ∀ p ∈ P_rest, w p ≠ none := fun p hp => hfin p (List.mem_filter.mp hp).1
    have hdisj_bs : ∀ b1 ∈ bs, ∀ b2 ∈ bs, b1 ≠ b2 →
        ∀ p ∈ P_rest, inBucket b1 p = true → inBucket b2 p = false := by
      intro b1 hb1 b2 hb2 hne p hp
      exact hdisj b1 (List.mem_cons_of_mem b hb1) b2 (List.mem_cons_of_mem b hb2) hne p
        (List.mem_filter.mp hp).1
    have hih := ih P_rest hfin_rest hdisj_bs hbnd.2
    have hsame : ∀ b' ∈ bs, P.filter (inBucket b') = P_rest.filter (inBucket b') := by
      intro b' hb'
      have hne : b' ≠ b := fun h => hbnd.1 (h ▸ hb')
      have hsub_pred : ∀ p ∈ P, inBucket b' p = true → inBucket b p = false := fun p hp h1 =>
        hdisj b' (List.mem_cons_of_mem b hb') b (by simp) hne p hp h1
      clear ih hih hsplit hdisj hdisj_bs hfin hfin_rest hbnd
      induction P with
      | nil => simp [P_rest]
      | cons p tl ihP =>
        have htl : ∀ q ∈ tl, inBucket b' q = true → inBucket b q = false :=
          fun q hq => hsub_pred q (List.mem_cons_of_mem p hq)
        change (p :: tl).filter (inBucket b') = ((p :: tl).filter (fun q => !inBucket b q)).filter (inBucket b')
        have ih' : tl.filter (inBucket b') = (tl.filter (fun q => !inBucket b q)).filter (inBucket b') := ihP htl
        cases hbp : inBucket b p
        · simp only [List.filter_cons, hbp, Bool.not_false, ↓reduceIte]
          cases hb'p : inBucket b' p <;> simp [ih']
        · simp only [List.filter_cons, hbp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hb'f : inBucket b' p = false := by
            cases h : inBucket b' p
            · rfl
            · have := hsub_pred p (by simp) h; rw [hbp] at this; cases this
          simp [hb'f, ih']
    have hsum_eq : optSum bs (fun b' => optSum (P.filter (inBucket b')) w) =
        optSum bs (fun b' => optSum (P_rest.filter (inBucket b')) w) := by
      clear ih hih hsplit hdisj hdisj_bs hfin hfin_rest hbnd
      induction bs with
      | nil => rfl
      | cons b' tl ihb =>
        simp only [optSum_cons, hsame b' (by simp), ihb (fun x hx => hsame x (List.mem_cons_of_mem b' hx))]
    rw [optSum_cons, hsum_eq, hsplit]
    exact optAdd_le_optAdd (optLe_refl _) hih

structure LaminarProblem (A U : Type) [DecidableEq A] [DecidableEq U] where
  nodes : List U
  nodesNodup : nodes.Nodup
  nodesComplete : ∀ u : U, u ∈ nodes
  family : U → List A
  familyNodup : ∀ u, (family u).Nodup
  familyNonempty : ∀ u, ∃ a, a ∈ family u
  distinct : ∀ u v, (∀ a, a ∈ family u ↔ a ∈ family v) → u = v
  laminar : ∀ u v, SubList (family u) (family v) ∨ SubList (family v) (family u) ∨
    DisjList (family u) (family v)
  demand : List A
  weight : U → Option Nat
  children : U → List U
  childrenNodup : ∀ u, (children u).Nodup
  childrenExact : ∀ u v, v ∈ children u ↔
    StrictSubList (family v) (family u) ∧
      ¬ ∃ z, StrictSubList (family v) (family z) ∧ StrictSubList (family z) (family u)
  roots : List U
  rootsNodup : roots.Nodup
  rootsExact : ∀ u, u ∈ roots ↔ ¬ ∃ v, StrictSubList (family u) (family v)
  demandCovered : ∀ a ∈ demand, ∃ u, a ∈ family u

variable {A U : Type} [DecidableEq A] [DecidableEq U]

def subListBool (xs ys : List A) : Bool :=
  xs.all (fun a => decide (a ∈ ys))

theorem subListBool_iff (xs ys : List A) : subListBool xs ys = true ↔ SubList xs ys := by
  simp [subListBool, List.all_eq_true, SubList]

def hasDemand (I : LaminarProblem A U) (u : U) : Bool :=
  (I.family u).any (fun a => decide (a ∈ I.demand))

theorem hasDemand_iff (I : LaminarProblem A U) (u : U) :
    hasDemand I u = true ↔ ∃ a ∈ I.demand, a ∈ I.family u := by
  simp only [hasDemand, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, hf, hd⟩; exact ⟨a, hd, hf⟩
  · rintro ⟨a, hd, hf⟩; exact ⟨a, hf, hd⟩

def hasResidual (I : LaminarProblem A U) (u : U) : Bool :=
  (I.family u).any (fun a =>
    decide (a ∈ I.demand) && !(I.children u).any (fun c => decide (a ∈ I.family c)))

theorem hasResidual_iff (I : LaminarProblem A U) (u : U) :
    hasResidual I u = true ↔
      ∃ a ∈ I.demand, a ∈ I.family u ∧ ∀ c ∈ I.children u, a ∉ I.family c := by
  simp only [hasResidual, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq]
  constructor
  · rintro ⟨a, hf, hd, hnc⟩; exact ⟨a, hd, hf, hnc⟩
  · rintro ⟨a, hd, hf, hnc⟩; exact ⟨a, hf, hd, hnc⟩

def ForestRecurrence (I : LaminarProblem A U) (f : U → Option Nat) : Prop :=
  ∀ u, f u =
    if !hasDemand I u then some 0
    else if hasResidual I u then I.weight u
    else optMin (I.weight u) (optSum (I.children u) f)

def SubCover (I : LaminarProblem A U) (u : U) (P : List U) : Prop :=
  P.Nodup ∧
  (∀ p ∈ P, SubList (I.family p) (I.family u)) ∧
  (∀ p ∈ P, I.weight p ≠ none) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → DisjList (I.family p) (I.family q)) ∧
  (∀ a ∈ I.demand, a ∈ I.family u → ∃ p ∈ P, a ∈ I.family p)

def GlobalCover (I : LaminarProblem A U) (P : List U) : Prop :=
  P.Nodup ∧
  (∀ p ∈ P, I.weight p ≠ none) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → DisjList (I.family p) (I.family q)) ∧
  (∀ a ∈ I.demand, ∃ p ∈ P, a ∈ I.family p)

private theorem strict_of_sub_ne (I : LaminarProblem A U) {u v : U}
    (hsub : SubList (I.family u) (I.family v)) (hne : u ≠ v) :
    StrictSubList (I.family u) (I.family v) := by
  refine ⟨hsub, ?_⟩
  by_cases hall : ∀ a ∈ I.family v, a ∈ I.family u
  · exfalso
    exact hne (I.distinct u v (fun a => ⟨hsub a, hall a⟩))
  · -- Decidable search over the finite list `I.family v`
    have hnotall : ¬ ((I.family v).all (fun a => decide (a ∈ I.family u)) = true) := by
      intro h
      apply hall
      intro a ha
      exact decide_eq_true_eq.mp (List.all_eq_true.mp h a ha)
    have hfalse : (I.family v).all (fun a => decide (a ∈ I.family u)) = false := by
      cases h : (I.family v).all (fun a => decide (a ∈ I.family u))
      · rfl
      · exact absurd h hnotall
    rcases List.all_eq_false.mp hfalse with ⟨a, hav, hanu⟩
    exact ⟨a, hav, fun h => hanu (decide_eq_true_eq.mpr h)⟩

private theorem children_disjoint (I : LaminarProblem A U) {u c1 c2 : U}
    (h1 : c1 ∈ I.children u) (h2 : c2 ∈ I.children u) (hne : c1 ≠ c2) :
    DisjList (I.family c1) (I.family c2) := by
  rcases I.laminar c1 c2 with hsub | hsub | hdisj
  · exfalso
    have hst := strict_of_sub_ne I hsub hne
    exact ((I.childrenExact u c1).mp h1).2 ⟨c2, hst, ((I.childrenExact u c2).mp h2).1⟩
  · exfalso
    have hst := strict_of_sub_ne I hsub hne.symm
    exact ((I.childrenExact u c2).mp h2).2 ⟨c1, hst, ((I.childrenExact u c1).mp h1).1⟩
  · exact hdisj

private theorem roots_disjoint (I : LaminarProblem A U) {r1 r2 : U}
    (h1 : r1 ∈ I.roots) (h2 : r2 ∈ I.roots) (hne : r1 ≠ r2) :
    DisjList (I.family r1) (I.family r2) := by
  rcases I.laminar r1 r2 with hsub | hsub | hdisj
  · exfalso
    exact ((I.rootsExact r1).mp h1) ⟨r2, strict_of_sub_ne I hsub hne⟩
  · exfalso
    exact ((I.rootsExact r2).mp h2) ⟨r1, strict_of_sub_ne I hsub hne.symm⟩
  · exact hdisj

private theorem exists_child_containing (I : LaminarProblem A U) (u : U) :
    ∀ (gap : Nat) (v : U), StrictSubList (I.family v) (I.family u) →
      (I.family u).length - (I.family v).length ≤ gap →
      ∃ c ∈ I.children u, SubList (I.family v) (I.family c)
  | 0, v, hst, hgap => by
    have hlt := nodup_length_lt_of_strictSubList (I.familyNodup v) hst
    omega
  | gap + 1, v, hst, hgap => by
    -- Decidable check whether any z in `I.nodes` lies strictly between `v` and `u`.
    let between (z : U) : Bool :=
      subListBool (I.family v) (I.family z) && decide (v ≠ z) &&
      subListBool (I.family z) (I.family u) && decide (z ≠ u)
    cases hfind : I.nodes.find? between with
    | none =>
      refine ⟨v, (I.childrenExact u v).mpr ⟨hst, ?_⟩, subList_refl _⟩
      rintro ⟨z, hvz, hzu⟩
      have hne1 : v ≠ z := by
        intro heq; subst heq
        rcases hvz.2 with ⟨a, ha, hna⟩; exact hna ha
      have hne2 : z ≠ u := by
        intro heq; subst heq
        rcases hzu.2 with ⟨a, ha, hna⟩; exact hna ha
      have hbt : between z = true := by
        simp [between, (subListBool_iff _ _).mpr hvz.1, (subListBool_iff _ _).mpr hzu.1, hne1, hne2]
      have hfalse := List.find?_eq_none.mp hfind z (I.nodesComplete z)
      exact hfalse hbt
    | some z =>
      have hbt := List.find?_some hfind
      simp only [between, Bool.and_eq_true, decide_eq_true_eq] at hbt
      have hvz : StrictSubList (I.family v) (I.family z) :=
        strict_of_sub_ne I ((subListBool_iff _ _).mp hbt.1.1.1) hbt.1.1.2
      have hzu : StrictSubList (I.family z) (I.family u) :=
        strict_of_sub_ne I ((subListBool_iff _ _).mp hbt.1.2) hbt.2
      have hlt_vz := nodup_length_lt_of_strictSubList (I.familyNodup v) hvz
      have hlt_zu := nodup_length_lt_of_strictSubList (I.familyNodup z) hzu
      obtain ⟨c, hc, hzc⟩ := exists_child_containing I u gap z hzu (by omega)
      exact ⟨c, hc, subList_trans hvz.1 hzc⟩

private theorem max_family_len (I : LaminarProblem A U) :
    ∃ M : Nat, ∀ u : U, (I.family u).length ≤ M := by
  refine ⟨I.nodes.foldr (fun u m => max (I.family u).length m) 0, ?_⟩
  intro u
  have hmem := I.nodesComplete u
  generalize I.nodes = xs at hmem
  induction xs with
  | nil => simp at hmem
  | cons x tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

private theorem exists_root_containing (I : LaminarProblem A U) :
    ∀ (M : Nat), (∀ w : U, (I.family w).length ≤ M) → ∀ (gap : Nat) (v : U),
      M - (I.family v).length ≤ gap →
      ∃ r ∈ I.roots, SubList (I.family v) (I.family r)
  | M, hM, 0, v, _hgap => by
    have hle := hM v
    refine ⟨v, (I.rootsExact v).mpr ?_, subList_refl _⟩
    rintro ⟨w, hvw⟩
    have hlt := nodup_length_lt_of_strictSubList (I.familyNodup v) hvw
    have hw := hM w
    omega
  | M, hM, gap + 1, v, hgap => by
    let above (z : U) : Bool := subListBool (I.family v) (I.family z) && decide (v ≠ z)
    cases hfind : I.nodes.find? above with
    | none =>
      refine ⟨v, (I.rootsExact v).mpr ?_, subList_refl _⟩
      rintro ⟨z, hvz⟩
      have hne : v ≠ z := by
        intro heq; subst heq; rcases hvz.2 with ⟨a, ha, hna⟩; exact hna ha
      have hab : above z = true := by
        simp [above, (subListBool_iff _ _).mpr hvz.1, hne]
      have hfalse := List.find?_eq_none.mp hfind z (I.nodesComplete z)
      exact hfalse hab
    | some z =>
      have hab := List.find?_some hfind
      simp only [above, Bool.and_eq_true, decide_eq_true_eq] at hab
      have hvz := strict_of_sub_ne I ((subListBool_iff _ _).mp hab.1) hab.2
      have hlt := nodup_length_lt_of_strictSubList (I.familyNodup v) hvz
      have hz := hM z
      obtain ⟨r, hr, hzr⟩ := exists_root_containing I M hM gap z (by omega)
      exact ⟨r, hr, subList_trans hvz.1 hzr⟩

private theorem assemble_disjoint_covers (I : LaminarProblem A U) (f : U → Option Nat)
    (buckets : List U) (hnd : buckets.Nodup)
    (hdisj_b : ∀ b1 ∈ buckets, ∀ b2 ∈ buckets, b1 ≠ b2 → DisjList (I.family b1) (I.family b2))
    (hex : ∀ b ∈ buckets, ∃ Pb, SubCover I b Pb ∧ optSum Pb I.weight = f b) :
    ∃ P, P.Nodup ∧
      (∀ p ∈ P, ∃ b ∈ buckets, SubList (I.family p) (I.family b)) ∧
      (∀ p ∈ P, I.weight p ≠ none) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → DisjList (I.family p) (I.family q)) ∧
      (∀ b ∈ buckets, ∀ a ∈ I.demand, a ∈ I.family b → ∃ p ∈ P, a ∈ I.family p) ∧
      optSum P I.weight = optSum buckets f := by
  induction buckets with
  | nil => refine ⟨[], List.nodup_nil, by simp, by simp, by simp, by simp, rfl⟩
  | cons b tl ihtl =>
    rw [List.nodup_cons] at hnd
    obtain ⟨Pb, ⟨hbnd, hbsub, hbfin, hbdisj, hbcov⟩, hbcost⟩ := hex b (by simp)
    obtain ⟨Ptl, htlnd, htlsub, htlfin, htldisj, htlcov, htlcost⟩ :=
      ihtl hnd.2
        (fun x hx y hy => hdisj_b x (List.mem_cons_of_mem b hx) y (List.mem_cons_of_mem b hy))
        (fun x hx => hex x (List.mem_cons_of_mem b hx))
    have hdisj_cross : ∀ p ∈ Pb, ∀ q ∈ Ptl, DisjList (I.family p) (I.family q) := by
      intro p hp q hq a hap haq
      rcases htlsub q hq with ⟨b', hb', hqb'⟩
      have hne : b ≠ b' := fun h => hnd.1 (h ▸ hb')
      exact hdisj_b b (by simp) b' (List.mem_cons_of_mem b hb') hne a (hbsub p hp a hap) (hqb' a haq)
    refine ⟨Pb ++ Ptl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hbnd, htlnd, fun p hp q hq heq => ?_⟩
      subst heq
      rcases I.familyNonempty p with ⟨a, hap⟩
      exact hdisj_cross p hp p hq a hap hap
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact ⟨b, by simp, hbsub p hp1⟩
      · rcases htlsub p hp2 with ⟨b', hb', hsub'⟩
        exact ⟨b', List.mem_cons_of_mem b hb', hsub'⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact hbfin p hp1
      · exact htlfin p hp2
    · intro p hp q hq hne
      rcases List.mem_append.mp hp with hp1 | hp2 <;>
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact hbdisj p hp1 q hq1 hne
      · exact hdisj_cross p hp1 q hq2
      · exact disjList_symm (hdisj_cross q hq1 p hp2)
      · exact htldisj p hp2 q hq2 hne
    · intro b' hb' a had ha
      rcases List.mem_cons.mp hb' with rfl | hbtl
      · rcases hbcov a had ha with ⟨p, hp, hap⟩
        exact ⟨p, List.mem_append_left Ptl hp, hap⟩
      · rcases htlcov b' hbtl a had ha with ⟨p, hp, hap⟩
        exact ⟨p, List.mem_append_right Pb hp, hap⟩
    · rw [optSum_append, optSum_cons, hbcost, htlcost]

private theorem laminar_subtree_opt (I : LaminarProblem A U) (f : U → Option Nat)
    (hrec : ForestRecurrence I f) :
    ∀ (bound : Nat) (u : U), (I.family u).length ≤ bound →
      (∀ P, SubCover I u P → optLe (f u) (optSum P I.weight)) ∧
      (∀ k, f u = some k → ∃ P, SubCover I u P ∧ optSum P I.weight = some k) := by
  intro bound
  induction bound with
  | zero =>
    intro u hle
    rcases I.familyNonempty u with ⟨a, ha⟩
    cases hfam : I.family u with
    | nil => rw [hfam] at ha; simp at ha
    | cons _ _ => rw [hfam] at hle; simp at hle
  | succ bound ih =>
    intro u hlen
    have hrec_u := hrec u
    constructor
    · -- Lower bound for any SubCover `P` of `u`.
      intro P ⟨hnd, hsub, hfin, hdisj, hcov⟩
      rw [hrec_u]
      cases hdem : hasDemand I u
      · -- No demand in `u`: `f u = some 0 ≤ optSum P w`.
        simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨k, hk⟩ := (optSum_isSome_iff P I.weight).mpr hfin
        rw [hk]; simp [optLe]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases huP : u ∈ P
        · -- `u ∈ P`: every other element of `P` would be disjoint from `u` yet inside `u`, impossible.
          have hP_eq : optSum P I.weight = I.weight u := by
            have hsingleton : ∀ p ∈ P, p = u := by
              intro p hp
              by_cases hpu : p = u
              · exact hpu
              · exfalso
                rcases I.familyNonempty p with ⟨a, hap⟩
                exact hdisj p hp u huP hpu a hap (hsub p hp a hap)
            cases P with
            | nil => simp at huP
            | cons x tl =>
              have hx : x = u := hsingleton x (by simp)
              subst hx
              cases tl with
              | nil => exact optSum_singleton x I.weight
              | cons y _ =>
                rw [List.nodup_cons] at hnd
                have hy : y = x := hsingleton y (by simp)
                subst hy
                exact absurd (by simp) hnd.1
          rw [hP_eq]
          cases hasResidual I u
          · exact optLe_min_left _ _
          · exact optLe_refl _
        · -- `u ∉ P`: every `p ∈ P` is strictly inside `u`, hence inside a unique child of `u`.
          have hp_in_child : ∀ p ∈ P, ∃ c ∈ I.children u, SubList (I.family p) (I.family c) := by
            intro p hp
            have hne : p ≠ u := fun h => huP (h ▸ hp)
            have hst := strict_of_sub_ne I (hsub p hp) hne
            exact exists_child_containing I u (I.family u).length p hst (Nat.sub_le _ _)
          -- Residual must be empty since `P` covers all demand in `u`.
          have hres_false : hasResidual I u = false := by
            cases hres : hasResidual I u
            · rfl
            · exfalso
              rcases (hasResidual_iff I u).mp hres with ⟨a, had, hau, hnochild⟩
              rcases hcov a had hau with ⟨p, hp, hap⟩
              rcases hp_in_child p hp with ⟨c, hc, hpc⟩
              exact hnochild c hc (hpc a hap)
          rw [hres_false]
          simp only [Bool.false_eq_true, ↓reduceIte]
          let inChild (c p : U) : Bool := subListBool (I.family p) (I.family c)
          have hchild_lb : ∀ c ∈ I.children u,
              optLe (f c) (optSum (P.filter (inChild c)) I.weight) := by
            intro c hc
            have hst_c : StrictSubList (I.family c) (I.family u) := ((I.childrenExact u c).mp hc).1
            have hlt_c := nodup_length_lt_of_strictSubList (I.familyNodup c) hst_c
            have hsubcov_c : SubCover I c (P.filter (inChild c)) := by
              refine ⟨nodup_filter _ hnd, ?_, ?_, ?_, ?_⟩
              · intro p hp
                exact (subListBool_iff _ _).mp (List.mem_filter.mp hp).2
              · intro p hp
                exact hfin p (List.mem_filter.mp hp).1
              · intro p hp q hq hne
                exact hdisj p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 hne
              · intro a had hac
                rcases hcov a had (hst_c.1 a hac) with ⟨p, hp, hap⟩
                rcases hp_in_child p hp with ⟨c', hc', hpc'⟩
                have hceq : c' = c := by
                  by_cases hne : c' = c
                  · exact hne
                  · exfalso
                    exact children_disjoint I hc' hc hne a (hpc' a hap) hac
                subst hceq
                exact ⟨p, List.mem_filter.mpr ⟨hp, (subListBool_iff _ _).mpr hpc'⟩, hap⟩
            exact (ih c (by omega)).1 _ hsubcov_c
          have hdisj_buckets : ∀ c1 ∈ I.children u, ∀ c2 ∈ I.children u, c1 ≠ c2 →
              ∀ p ∈ P, inChild c1 p = true → inChild c2 p = false := by
            intro c1 hc1 c2 hc2 hne p _ h1
            cases h2 : inChild c2 p
            · rfl
            · exfalso
              rcases I.familyNonempty p with ⟨a, hap⟩
              have ha1 := (subListBool_iff _ _).mp h1 a hap
              have ha2 := (subListBool_iff _ _).mp h2 a hap
              exact children_disjoint I hc1 hc2 hne a ha1 ha2
          have hsum_children := optSum_le_of_pointwise (I.children u) f
            (fun c => optSum (P.filter (inChild c)) I.weight) hchild_lb
          have hpack := optSum_disjoint_union_le (I.children u) P inChild I.weight
            hfin hdisj_buckets (I.childrenNodup u)
          exact optLe_trans (optLe_min_right _ _) (optLe_trans hsum_children hpack)
    · -- Attainment: if `f u = some k`, construct `SubCover I u P` with exact cost `some k`.
      intro k hfk
      rw [hrec_u] at hfk
      cases hdem : hasDemand I u
      · simp only [hdem, Bool.not_false, ↓reduceIte] at hfk
        refine ⟨[], ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩, hfk⟩
        · intro _ h; simp at h
        · intro _ h; simp at h
        · intro _ h; simp at h
        · intro a had hau
          exfalso
          have := (hasDemand_iff I u).mpr ⟨a, had, hau⟩
          rw [hdem] at this; cases this
      · simp only [hdem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfk
        have takeU : I.weight u = some k → ∃ P, SubCover I u P ∧ optSum P I.weight = some k := by
          intro hwu
          refine ⟨[u], ⟨by simp, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro p hp; simp at hp; subst hp; exact subList_refl _
          · intro p hp; simp at hp; subst hp; rw [hwu]; simp
          · intro p hp q hq hne; simp at hp hq; exact absurd (hp.trans hq.symm) hne
          · intro a _ hau; exact ⟨u, by simp, hau⟩
          · rw [optSum_singleton, hwu]
        cases hres : hasResidual I u
        · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hfk
          have takeChildren : optSum (I.children u) f = some k →
              ∃ P, SubCover I u P ∧ optSum P I.weight = some k := by
            intro hsum_k
            have hcs : ∀ c ∈ I.children u, ∃ Pc, SubCover I c Pc ∧ optSum Pc I.weight = f c := by
              intro c hc
              have hfin_c : f c ≠ none :=
                (optSum_isSome_iff (I.children u) f).mp ⟨k, hsum_k⟩ c hc
              cases hfc : f c with
              | none => exact absurd hfc hfin_c
              | some kc =>
                have hst_c := ((I.childrenExact u c).mp hc).1
                have hlt_c := nodup_length_lt_of_strictSubList (I.familyNodup c) hst_c
                obtain ⟨Pc, hsc, hcost⟩ := (ih c (by omega)).2 kc hfc
                exact ⟨Pc, hsc, hcost⟩
            obtain ⟨P, hPnd, hPsub, hPfin, hPdisj, hPcov, hPcost⟩ :=
              assemble_disjoint_covers I f (I.children u) (I.childrenNodup u)
                (fun c1 hc1 c2 hc2 => children_disjoint I hc1 hc2) hcs
            refine ⟨P, ⟨hPnd, ?_, hPfin, hPdisj, ?_⟩, hPcost.trans hsum_k⟩
            · intro p hp
              rcases hPsub p hp with ⟨c, hc, hpc⟩
              exact subList_trans hpc ((I.childrenExact u c).mp hc).1.1
            · intro a had hau
              have hinc : ∃ c ∈ I.children u, a ∈ I.family c := by
                by_cases hex : ∃ c ∈ I.children u, a ∈ I.family c
                · exact hex
                · exfalso
                  have htr := (hasResidual_iff I u).mpr ⟨a, had, hau, fun c hc hac => hex ⟨c, hc, hac⟩⟩
                  rw [hres] at htr; cases htr
              rcases hinc with ⟨c, hc, hac⟩
              exact hPcov c hc a had hac
          cases hwu : I.weight u with
          | none =>
            rw [hwu] at hfk
            simp only [optMin] at hfk
            exact takeChildren hfk
          | some wu =>
            rw [hwu] at hfk
            cases hsum : optSum (I.children u) f with
            | none =>
              rw [hsum] at hfk
              simp only [optMin] at hfk
              exact takeU (hwu.trans hfk)
            | some ws =>
              rw [hsum] at hfk
              simp only [optMin] at hfk
              injection hfk with hmin
              by_cases hle : wu ≤ ws
              · exact takeU (hwu.trans (congrArg some (by omega)))
              · exact takeChildren (hsum.trans (congrArg some (by omega)))
        · simp only [hres, ↓reduceIte] at hfk
          exact takeU hfk

/-- P3 main theorem (discharging `LaminarForestDPObligation.recurrence_is_optimal`):
the inclusion-forest DP recurrence gives an exact lower bound for every conflict-free
cover, constructs an attaining cover whenever finite, and certifies infeasibility when
infinite (`none`). -/
theorem laminar_dp_optimal (I : LaminarProblem A U) (f : U → Option Nat)
    (hrec : ForestRecurrence I f) :
    (∀ P, GlobalCover I P → optLe (optSum I.roots f) (optSum P I.weight)) ∧
    (∀ k, optSum I.roots f = some k → ∃ P, GlobalCover I P ∧ optSum P I.weight = some k) ∧
    (optSum I.roots f = none → ¬ ∃ P, GlobalCover I P) := by
  obtain ⟨M, hM⟩ := max_family_len I
  have hsub := laminar_subtree_opt I f hrec M
  have hlb : ∀ P, GlobalCover I P → optLe (optSum I.roots f) (optSum P I.weight) := by
    intro P ⟨hnd, hfin, hdisj, hcov⟩
    let inRoot (r p : U) : Bool := subListBool (I.family p) (I.family r)
    have hroot_lb : ∀ r ∈ I.roots, optLe (f r) (optSum (P.filter (inRoot r)) I.weight) := by
      intro r hr
      have hsc : SubCover I r (P.filter (inRoot r)) := by
        refine ⟨nodup_filter _ hnd, ?_, ?_, ?_, ?_⟩
        · intro p hp; exact (subListBool_iff _ _).mp (List.mem_filter.mp hp).2
        · intro p hp; exact hfin p (List.mem_filter.mp hp).1
        · intro p hp q hq hne
          exact hdisj p (List.mem_filter.mp hp).1 q (List.mem_filter.mp hq).1 hne
        · intro a had har
          rcases hcov a had with ⟨p, hp, hap⟩
          obtain ⟨r', hr', hpr'⟩ := exists_root_containing I M hM M p (Nat.sub_le _ _)
          have hreq : r' = r := by
            by_cases hne : r' = r
            · exact hne
            · exfalso
              exact roots_disjoint I hr' hr hne a (hpr' a hap) har
          subst hreq
          exact ⟨p, List.mem_filter.mpr ⟨hp, (subListBool_iff _ _).mpr hpr'⟩, hap⟩
      exact (hsub r (hM r)).1 _ hsc
    have hdisj_roots : ∀ r1 ∈ I.roots, ∀ r2 ∈ I.roots, r1 ≠ r2 →
        ∀ p ∈ P, inRoot r1 p = true → inRoot r2 p = false := by
      intro r1 hr1 r2 hr2 hne p _ h1
      cases h2 : inRoot r2 p
      · rfl
      · exfalso
        rcases I.familyNonempty p with ⟨a, hap⟩
        exact roots_disjoint I hr1 hr2 hne a
          ((subListBool_iff _ _).mp h1 a hap) ((subListBool_iff _ _).mp h2 a hap)
    have h1 := optSum_le_of_pointwise I.roots f (fun r => optSum (P.filter (inRoot r)) I.weight) hroot_lb
    have h2 := optSum_disjoint_union_le I.roots P inRoot I.weight hfin hdisj_roots I.rootsNodup
    exact optLe_trans h1 h2
  refine ⟨hlb, ?_, ?_⟩
  · intro k hfk
    have hrs : ∀ r ∈ I.roots, ∃ Pr, SubCover I r Pr ∧ optSum Pr I.weight = f r := by
      intro r hr
      have hfin_r : f r ≠ none := (optSum_isSome_iff I.roots f).mp ⟨k, hfk⟩ r hr
      cases hfr : f r with
      | none => exact absurd hfr hfin_r
      | some kr =>
        obtain ⟨Pr, hsc, hcost⟩ := (hsub r (hM r)).2 kr hfr
        exact ⟨Pr, hsc, hcost⟩
    obtain ⟨P, hPnd, _, hPfin, hPdisj, hPcov, hPcost⟩ :=
      assemble_disjoint_covers I f I.roots I.rootsNodup
        (fun r1 hr1 r2 hr2 => roots_disjoint I hr1 hr2) hrs
    refine ⟨P, ⟨hPnd, hPfin, hPdisj, ?_⟩, hPcost.trans hfk⟩
    intro a had
    rcases I.demandCovered a had with ⟨u, hau⟩
    obtain ⟨r, hr, hur⟩ := exists_root_containing I M hM M u (Nat.sub_le _ _)
    exact hPcov r hr a had (hur a hau)
  · intro hnone ⟨P, hcov⟩
    have hle := hlb P hcov
    rw [hnone] at hle
    obtain ⟨k, hk⟩ := (optSum_isSome_iff P I.weight).mpr hcov.2.1
    rw [hk] at hle
    exact hle

end LaminarDP

end RepairPlan

#print axioms RepairPlan.knownDifferent_iff_not_inImage
#print axioms RepairPlan.knownEqual_iff_singleton
#print axioms RepairPlan.certificate_drift_sound
#print axioms RepairPlan.disputed_consumer_history_indistinguishable
#print axioms RepairPlan.missing_member_edited_sibling
#print axioms RepairPlan.consumer_pass_does_not_certify_lineage
#print axioms RepairPlan.static_plan_not_hindsight_optimal
#print axioms RepairPlan.clique_iff_env
#print axioms RepairPlan.compatible_not_transitive
#print axioms RepairPlan.greedy_batching_violates_precedence
#print axioms RepairPlan.matching_cycle_no_two_batches
#print axioms RepairPlan.matching_cycle_three_mixed_batches
#print axioms RepairPlan.matching_cycle_isolated_needs_four
#print axioms RepairPlan.isolation_gap_two_x
#print axioms RepairPlan.isolated_two_layer_optimal
#print axioms RepairPlan.first_check_pin_insufficient
#print axioms RepairPlan.preflight_union_prevents_midbatch_pin_abort
#print axioms RepairPlan.final_records_current
#print axioms RepairPlan.historic_graphs_preserved
#print axioms RepairPlan.outside_demand_conflict_infeasible
#print axioms RepairPlan.disjoint_singleton_env_coupling
#print axioms RepairPlan.laminar_dp_optimal
