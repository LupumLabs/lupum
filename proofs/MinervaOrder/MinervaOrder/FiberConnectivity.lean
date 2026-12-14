/-
Fixed-skeleton fiber connectivity (S818 intake).

The question. A hidden schedule is a word over one occurrence set.
Are two legal schedules over one executed set joined by adjacent
transpositions through legal schedules? This is the one-dimensional
filler: independent moves commute one step at a time. The statement
is combinatorial. An equal executed set does not by itself fix the
observer's evidence; the gate is taken as a fixed-skeleton
presentation with the observation fences already compiled into its
enabling, and a swap is legal only when the gate says so. The
two-cells that would make paths equivalent are not stated here, and
the quotient across skeletons is a separate obligation.

What the module owns:

* over a union-closed set family, two basic words with one executed
  set are joined by a counted path of adjacent transpositions whose
  every vertex is basic, in at most `n.choose 2` steps; the
  target-first bubble moves an occurrence that is feasible alone,
  as the target's first occurrence is, to the front in as many steps
  as its index (`connected`, `bubble`);
* one witness of a property yields a path from every witness
  (`exists_path_of_exists`);
* a gate whose enabling is monotone in the executed set has
  union-closed reachable sets, and its legal words are exactly the
  basic words, so every fixed-skeleton slice of a monotone gate is
  connected (`MonotoneGate.feasible_union`, `MonotoneGate.legal_iff`,
  `MonotoneGate.connected`);
* a disjunctive threshold, not prime, is monotone and decided
  connected; the exclusive-or reception breaker is decided
  non-monotone with its six-word table (`orGate_connected`,
  `xorGate_words`).

Premise. The gate generates the whole admissible language: complete
words are its maximal legal words, and no separate endpoint filter
selects among them. The report's fixed-skeleton breakers with such
endpoints are non-monotone guards: exclusive-or reception, eager and
lag capacities, a side-effect lock. A history-sensitive endpoint
filter lies outside the premise. A cross-cut correlation separates two
skeletons and belongs to the quotient.

Statement discipline. `UnionClosed` carries closure under binary union
only; accessibility, the second antimatroid axiom, is unused.
`MonotoneGate` carries monotonicity of enabling only. Paths are
counted and every vertex after the first is basic.

Non-claims. No inter-skeleton result, no branch-substitution
generator, no endpoint filter, no complexity statement, no claim that
a non-monotone gate is disconnected in general. The base machine of
`TwoPlaneRealizability` is not instantiated here. `FenceBridge`
instantiates it: with each observation fence read on the later
occurrence, the run prefixes of a realized skeleton are the legal
words of a monotone gate (`FenceBridge.Skeleton.runPrefix_iff_late`),
so `MonotoneGate.connected` applies to them.
`minerva/src/metis/tests/history/fiber_audit.rs` explores the same reading at
carrier size. Not claimed: connectivity of the machine prefixes that
check each observation when it shows, which are not locally persistent
in general (`FenceBridge.spoilSk_not_locallyPersistent`), or of runs
with a repeated object receipt, which are outside the bridge. The
certificate the base machine already holds is the per-witness floor
construction `TwoPlaneBridge.closedFloor_replay`, which needs no
connectivity.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.SetNotationForOrder
import Mathlib.Topology.Path

namespace MinervaOrder

namespace FiberConnectivity

variable {α : Type*} [DecidableEq α]

/-! ## Union-closed families and basic words -/

/-- A family of executed sets closed under binary union. Every
antimatroid is one; accessibility is not needed for connectivity. -/
structure UnionClosed (α : Type*) [DecidableEq α] where
  /-- The feasible executed sets. -/
  Feasible : Finset α → Prop
  /-- Closure under union. -/
  union : ∀ s t, Feasible s → Feasible t → Feasible (s ∪ t)

/-- Basic words from an executed set `s`: each occurrence is new and
each extended executed set is feasible. -/
def BasicFrom (F : UnionClosed α) : Finset α → List α → Prop
  | _, [] => True
  | s, x :: v => x ∉ s ∧ F.Feasible (insert x s) ∧ BasicFrom F (insert x s) v

/-- A basic word: a basic word from the empty executed set. -/
def Basic (F : UnionClosed α) (w : List α) : Prop := BasicFrom F ∅ w

theorem basicFrom_cons (F : UnionClosed α) (s : Finset α) (x : α) (v : List α) :
    BasicFrom F s (x :: v) ↔
      x ∉ s ∧ F.Feasible (insert x s) ∧ BasicFrom F (insert x s) v :=
  Iff.rfl

/-- Basic words are duplicate-free and avoid the executed set. -/
theorem BasicFrom.nodup (F : UnionClosed α) :
    ∀ (s : Finset α) (w : List α), BasicFrom F s w →
      w.Nodup ∧ ∀ x ∈ w, x ∉ s
  | _, [], _ => ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | s, x :: v, ⟨hx, _, hv⟩ => by
    obtain ⟨hnd, hout⟩ := BasicFrom.nodup F (insert x s) v hv
    refine ⟨List.nodup_cons.mpr ⟨fun hxv => hout x hxv (Finset.mem_insert_self x s), hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyv
    · exact hx
    · exact fun hys => hout y hyv (Finset.mem_insert_of_mem hys)

theorem Basic.nodup {F : UnionClosed α} {w : List α} (h : Basic F w) : w.Nodup :=
  (BasicFrom.nodup F ∅ w h).1

/-- Contraction by an occurrence: the family of sets feasible once the
occurrence is added. -/
def UnionClosed.contract (F : UnionClosed α) (y : α) : UnionClosed α where
  Feasible s := F.Feasible (insert y s)
  union s t hs ht := by
    have h := F.union _ _ hs ht
    rwa [← Finset.insert_union_distrib] at h

theorem contract_feasible (F : UnionClosed α) (y : α) (s : Finset α) :
    (F.contract y).Feasible s ↔ F.Feasible (insert y s) :=
  Iff.rfl

/-- Basic words from a set, read in the contraction. -/
theorem basicFrom_contract (F : UnionClosed α) (y : α) :
    ∀ (s : Finset α) (v : List α), y ∉ v →
      (BasicFrom (F.contract y) s v ↔ BasicFrom F (insert y s) v)
  | _, [], _ => Iff.rfl
  | s, x :: v, hy => by
    have hxy : x ≠ y := fun h => hy (h ▸ List.mem_cons_self)
    have hyv : y ∉ v := fun h => hy (List.mem_cons_of_mem x h)
    simp only [basicFrom_cons, contract_feasible, Finset.mem_insert, hxy, false_or,
      Finset.insert_comm x y s]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      basicFrom_contract F y (insert x s) v hyv

theorem basic_cons_iff (F : UnionClosed α) (y : α) (v : List α) :
    Basic F (y :: v) ↔ y ∉ v ∧ F.Feasible {y} ∧ Basic (F.contract y) v := by
  constructor
  · intro h
    have hy : y ∉ v := (List.nodup_cons.mp (BasicFrom.nodup F ∅ _ h).1).1
    refine ⟨hy, by simpa using h.2.1, ?_⟩
    have := h.2.2
    rw [Finset.insert_empty] at this
    exact (basicFrom_contract F y ∅ v hy).mpr (by simpa using this)
  · rintro ⟨hy, hf, hv⟩
    refine ⟨Finset.notMem_empty y, by simpa using hf, ?_⟩
    have := (basicFrom_contract F y ∅ v hy).mp hv
    simpa using this

/-! ## Adjacent transpositions and counted paths -/

/-- One adjacent transposition. -/
def AdjSwap (w w' : List α) : Prop :=
  ∃ u x y v, w = u ++ x :: y :: v ∧ w' = u ++ y :: x :: v

omit [DecidableEq α] in
theorem AdjSwap.perm {w w' : List α} (h : AdjSwap w w') : w.Perm w' := by
  obtain ⟨u, x, y, v, rfl, rfl⟩ := h
  exact List.Perm.append_left u (List.Perm.swap y x v)

omit [DecidableEq α] in
theorem AdjSwap.cons (a : α) {w w' : List α} (h : AdjSwap w w') :
    AdjSwap (a :: w) (a :: w') := by
  obtain ⟨u, x, y, v, rfl, rfl⟩ := h
  exact ⟨a :: u, x, y, v, rfl, rfl⟩

/-- A step: an adjacent transposition whose result is basic. -/
def Step (F : UnionClosed α) (w w' : List α) : Prop := AdjSwap w w' ∧ Basic F w'

/-- A counted path of steps. -/
inductive Path (F : UnionClosed α) : ℕ → List α → List α → Prop
  | refl (w : List α) : Path F 0 w w
  | tail {n : ℕ} {w w' w'' : List α} :
      Path F n w w' → Step F w' w'' → Path F (n + 1) w w''

theorem Path.perm {F : UnionClosed α} {n : ℕ} {w w' : List α}
    (p : Path F n w w') : w.Perm w' := by
  induction p with
  | refl w => exact List.Perm.refl w
  | tail _ s ih => exact ih.trans s.1.perm

theorem Path.basic_right {F : UnionClosed α} {n : ℕ} {w w' : List α}
    (hw : Basic F w) (p : Path F n w w') : Basic F w' := by
  induction p with
  | refl w => exact hw
  | tail _ s _ => exact s.2

theorem Path.trans {F : UnionClosed α} {m n : ℕ} {w w' w'' : List α}
    (p : Path F m w w') (q : Path F n w' w'') : Path F (m + n) w w'' := by
  induction q with
  | refl _ => exact p
  | tail _ s ih => exact Path.tail (ih p) s

/-- Steps in a contraction lift under the contracted occurrence. -/
theorem Path.cons {F : UnionClosed α} {a : α} {n : ℕ} {u u' : List α}
    (ha : a ∉ u) (hfa : F.Feasible {a}) (p : Path (F.contract a) n u u') :
    Path F n (a :: u) (a :: u') := by
  induction p with
  | refl w => exact Path.refl _
  | tail p s ih =>
    refine Path.tail (ih ha) ⟨s.1.cons a, ?_⟩
    rw [basic_cons_iff]
    refine ⟨fun h => ha ?_, hfa, s.2⟩
    exact (p.perm.trans s.1.perm).mem_iff.mpr h

/-! ## The bubble and the connectivity theorem -/

/-- **The bubble.** A basic word moves any occurrence that is feasible
alone to its front, in as many basic steps as the occurrence's
index. -/
theorem bubble (F : UnionClosed α) :
    ∀ (w : List α) (x : α), Basic F w → x ∈ w → F.Feasible {x} →
      Path F (w.idxOf x) w (x :: w.erase x)
  | [], x, _, hx, _ => (List.not_mem_nil hx).elim
  | y :: v, x, hw, hx, hfx => by
    by_cases hxy : x = y
    · subst hxy
      simp only [List.idxOf_cons_self, List.erase_cons_head]
      exact Path.refl _
    · obtain ⟨hyv, hfy, hv⟩ := (basic_cons_iff F y v).mp hw
      have hxv : x ∈ v := List.mem_of_ne_of_mem hxy hx
      have hfx' : (F.contract y).Feasible {x} := by
        rw [contract_feasible, Finset.insert_eq, Finset.union_comm]
        exact F.union _ _ hfx hfy
      have inner := bubble (F.contract y) v x hv hxv hfx'
      have lifted : Path F (v.idxOf x) (y :: v) (y :: x :: v.erase x) :=
        Path.cons hyv hfy inner
      have hbasic : Basic F (y :: x :: v.erase x) := lifted.basic_right hw
      rw [List.idxOf_cons_ne v (Ne.symm hxy), List.erase_cons_tail (by simpa using Ne.symm hxy)]
      refine Path.tail lifted ⟨⟨[], y, x, v.erase x, rfl, rfl⟩, ?_⟩
      obtain ⟨hy', hfy', hrest⟩ := (basic_cons_iff F y _).mp hbasic
      obtain ⟨hx', hfx'', hrest'⟩ := (basic_cons_iff _ x _).mp hrest
      rw [contract_feasible] at hfx''
      refine (basic_cons_iff F x _).mpr ⟨?_, hfx, ?_⟩
      · intro h
        rcases List.mem_cons.mp h with h | h
        · exact hxy h
        · exact hx' h
      refine (basic_cons_iff _ y _).mpr ⟨fun h => hy' (List.mem_cons_of_mem x h), ?_, ?_⟩
      · rw [contract_feasible, Finset.pair_comm]
        exact hfx''
      · have hyv' : y ∉ v.erase x := fun h => hy' (List.mem_cons_of_mem x h)
        unfold Basic at hrest' ⊢
        rw [basicFrom_contract _ x ∅ _ hx'] at hrest'
        rw [basicFrom_contract _ y ∅ _ hyv']
        have h1 := (basicFrom_contract F y (insert x ∅) _ hyv').mp hrest'
        rw [Finset.insert_comm] at h1
        exact (basicFrom_contract F x (insert y ∅) _ hx').mpr h1

/-- Removing an occurrence from a duplicate-free word removes it from the
executed set. -/
theorem toFinset_erase_of_nodup {w : List α} (hw : w.Nodup) (x : α) :
    (w.erase x).toFinset = w.toFinset.erase x := by
  ext y
  simp only [List.mem_toFinset, Finset.mem_erase]
  rw [hw.mem_erase_iff]

/-- **Fixed-skeleton connectivity.** Two basic words over one executed
set are joined by a counted path of basic adjacent transpositions, at
most `n.choose 2` of them. -/
theorem connected (F : UnionClosed α) :
    ∀ (w' w : List α), Basic F w → Basic F w' → w.toFinset = w'.toFinset →
      ∃ n, Path F n w w' ∧ n ≤ w.length.choose 2
  | [], w, _, _, h => by
    have : w = [] := (List.toFinset_eq_empty_iff w).mp (by simpa using h)
    subst this
    exact ⟨0, Path.refl _, Nat.zero_le _⟩
  | x :: v', w, hw, hw', h => by
    obtain ⟨hxv', hfx, hv'⟩ := (basic_cons_iff F x v').mp hw'
    have hx : x ∈ w := by
      rw [← List.mem_toFinset, h]
      exact List.mem_toFinset.mpr List.mem_cons_self
    have p₁ := bubble F w x hw hx hfx
    have hbasic := p₁.basic_right hw
    obtain ⟨hxe, -, herase⟩ := (basic_cons_iff F x _).mp hbasic
    have hset : (w.erase x).toFinset = v'.toFinset := by
      rw [toFinset_erase_of_nodup hw.nodup, h, List.toFinset_cons,
        Finset.erase_insert (List.mem_toFinset.not.mpr hxv')]
    obtain ⟨n, p₂, hn⟩ := connected (F.contract x) v' (w.erase x) herase hv' hset
    refine ⟨w.idxOf x + n, p₁.trans (Path.cons hxe hfx p₂), ?_⟩
    have hidx : w.idxOf x < w.length := List.idxOf_lt_length_iff.mpr hx
    have hlen : (w.erase x).length = w.length - 1 := List.length_erase_of_mem hx
    obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 :=
      ⟨w.length - 1, by have := List.length_pos_of_mem hx; omega⟩
    rw [hlen, hm] at hn
    rw [hm] at hidx
    rw [hm, Nat.choose_two_right, Nat.triangle_succ]
    rw [Nat.choose_two_right] at hn
    simp only [Nat.add_sub_cancel] at hn
    generalize m * (m - 1) / 2 = q at hn ⊢
    omega

/-- **Per-witness reachability.** On a connected skeleton, one witness
of a property yields a path to the property from every basic word. -/
theorem exists_path_of_exists {F : UnionClosed α} (P : List α → Prop) {w : List α}
    (hw : Basic F w) (hex : ∃ t, Basic F t ∧ t.toFinset = w.toFinset ∧ P t) :
    ∃ n t, Path F n w t ∧ P t := by
  obtain ⟨t, ht, hset, hP⟩ := hex
  obtain ⟨n, p, -⟩ := connected F t w hw ht hset.symm
  exact ⟨n, t, p, hP⟩

/-! ## Monotone gates

A gate enables an occurrence at an executed set. When enabling is
monotone in the set, the reachable sets are union-closed and the legal
words are exactly the basic words, so the connectivity theorem applies
with no prime-enabling premise. -/

/-- Legal words of a gate from an executed set: each occurrence is new
and enabled at the set executed before it. -/
def LegalFrom (E : α → Finset α → Prop) : Finset α → List α → Prop
  | _, [] => True
  | s, x :: v => x ∉ s ∧ E x s ∧ LegalFrom E (insert x s) v

/-- A legal word of a gate. -/
def Legal (E : α → Finset α → Prop) (w : List α) : Prop := LegalFrom E ∅ w

instance decidableLegalFrom (E : α → Finset α → Prop) [∀ x s, Decidable (E x s)] :
    ∀ (s : Finset α) (w : List α), Decidable (LegalFrom E s w)
  | _, [] => isTrue trivial
  | s, x :: v =>
    haveI := decidableLegalFrom E (insert x s) v
    inferInstanceAs (Decidable (x ∉ s ∧ E x s ∧ LegalFrom E (insert x s) v))

instance decidableLegal (E : α → Finset α → Prop) [∀ x s, Decidable (E x s)] (w : List α) :
    Decidable (Legal E w) :=
  decidableLegalFrom E ∅ w

/-- A gate whose enabling is monotone in the executed set. -/
structure MonotoneGate (α : Type*) where
  /-- Enabling of an occurrence at an executed set. -/
  Enabled : α → Finset α → Prop
  /-- Monotonicity in the executed set. -/
  mono : ∀ x s t, s ⊆ t → Enabled x s → Enabled x t

/-- The reachable executed sets of a gate. -/
inductive MonotoneGate.Feasible (G : MonotoneGate α) : Finset α → Prop
  | empty : G.Feasible ∅
  | insert {s : Finset α} {x : α} :
      G.Feasible s → x ∉ s → G.Enabled x s → G.Feasible (insert x s)

/-- Reachable sets are closed under union: replay the second set's
occurrences after the first, each still enabled by monotonicity. -/
theorem MonotoneGate.feasible_union (G : MonotoneGate α) (s : Finset α) :
    ∀ t, G.Feasible s → G.Feasible t → G.Feasible (s ∪ t) := by
  intro t hs ht
  induction ht with
  | empty => simpa using hs
  | @insert t' x _ hx hen ih =>
    rw [Finset.union_insert]
    by_cases hmem : x ∈ s ∪ t'
    · rwa [Finset.insert_eq_of_mem hmem]
    · exact MonotoneGate.Feasible.insert ih hmem
        (G.mono x t' (s ∪ t') Finset.subset_union_right hen)

/-- The union-closed family of a monotone gate. -/
def MonotoneGate.family (G : MonotoneGate α) : UnionClosed α where
  Feasible := G.Feasible
  union := G.feasible_union

/-- An occurrence of a reachable set was enabled at a subset that
omits it. -/
theorem MonotoneGate.exists_enabled_of_mem (G : MonotoneGate α) {u : Finset α}
    (hu : G.Feasible u) {x : α} (hx : x ∈ u) :
    ∃ s', s' ⊆ u.erase x ∧ G.Enabled x s' := by
  induction hu with
  | empty => exact absurd hx (Finset.notMem_empty x)
  | @insert s y hs hy hen ih =>
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ⟨s, by rw [Finset.erase_insert hy], hen⟩
    · obtain ⟨s', hsub, hen'⟩ := ih hxs
      refine ⟨s', hsub.trans ?_, hen'⟩
      rw [Finset.erase_insert_of_ne (fun h => hy (by rw [h]; exact hxs))]
      exact Finset.subset_insert y (s.erase x)

/-- At a reachable set, a new occurrence is enabled exactly when the
extended set is reachable. -/
theorem MonotoneGate.enabled_iff (G : MonotoneGate α) {s : Finset α}
    (hs : G.Feasible s) {x : α} (hx : x ∉ s) :
    G.Enabled x s ↔ G.Feasible (insert x s) := by
  constructor
  · exact MonotoneGate.Feasible.insert hs hx
  · intro h
    obtain ⟨s', hsub, hen⟩ := G.exists_enabled_of_mem h (Finset.mem_insert_self x s)
    rw [Finset.erase_insert hx] at hsub
    exact G.mono x s' s hsub hen

/-- **Legal words are the basic words.** -/
theorem MonotoneGate.legalFrom_iff (G : MonotoneGate α) :
    ∀ (s : Finset α) (w : List α), G.Feasible s →
      (LegalFrom G.Enabled s w ↔ BasicFrom G.family s w)
  | _, [], _ => Iff.rfl
  | s, x :: v, hs => by
    show x ∉ s ∧ G.Enabled x s ∧ LegalFrom G.Enabled (insert x s) v ↔
      x ∉ s ∧ G.Feasible (insert x s) ∧ BasicFrom G.family (insert x s) v
    constructor
    · rintro ⟨hx, hen, hv⟩
      have hf := (G.enabled_iff hs hx).mp hen
      exact ⟨hx, hf, (G.legalFrom_iff _ v hf).mp hv⟩
    · rintro ⟨hx, hf, hv⟩
      exact ⟨hx, (G.enabled_iff hs hx).mpr hf, (G.legalFrom_iff _ v hf).mpr hv⟩

theorem MonotoneGate.legal_iff (G : MonotoneGate α) (w : List α) :
    Legal G.Enabled w ↔ Basic G.family w :=
  G.legalFrom_iff ∅ w MonotoneGate.Feasible.empty

/-- **Monotone gates are fixed-skeleton connected.** Two legal words of
a monotone gate over one executed set are joined by adjacent
transpositions through legal words, at most `n.choose 2` of them. -/
theorem MonotoneGate.connected (G : MonotoneGate α) {w w' : List α}
    (hw : Legal G.Enabled w) (hw' : Legal G.Enabled w')
    (h : w.toFinset = w'.toFinset) :
    ∃ n, Path G.family n w w' ∧ n ≤ w.length.choose 2 :=
  FiberConnectivity.connected G.family w' w ((G.legal_iff w).mp hw)
    ((G.legal_iff w').mp hw') h

/-- Every step of a monotone gate's path lands on a legal word. -/
theorem MonotoneGate.step_legal (G : MonotoneGate α) {w w' : List α}
    (s : Step G.family w w') : Legal G.Enabled w' :=
  (G.legal_iff w').mpr s.2

/-! ## A disjunctive threshold is monotone

A report that any of two receipts can support is not prime enabling,
yet monotone, so its schedule language stays connected. -/

/-- Two receipts `0` and `1`, a report `2` supported by either, and a
delivery `3` that needs the first receipt. -/
def orGateEnabled : Fin 4 → Finset (Fin 4) → Prop
  | 2, s => 0 ∈ s ∨ 1 ∈ s
  | 3, s => 0 ∈ s
  | _, _ => True

instance : ∀ x s, Decidable (orGateEnabled x s)
  | 2, s => inferInstanceAs (Decidable (0 ∈ s ∨ 1 ∈ s))
  | 3, s => inferInstanceAs (Decidable (0 ∈ s))
  | 0, _ => inferInstanceAs (Decidable True)
  | 1, _ => inferInstanceAs (Decidable True)

theorem orGate_mono : ∀ (x : Fin 4) (s t : Finset (Fin 4)), s ⊆ t →
    orGateEnabled x s → orGateEnabled x t := by
  decide

/-- The disjunctive gate. -/
def orGate : MonotoneGate (Fin 4) := ⟨orGateEnabled, orGate_mono⟩

/-- The report can follow either receipt: two legal words with the
report at position one, connected through the legal word with the
report last. -/
theorem orGate_words :
    Legal orGateEnabled [0, 2, 1, 3] ∧ Legal orGateEnabled [1, 2, 0, 3] ∧
      Legal orGateEnabled [0, 1, 2, 3] ∧ Legal orGateEnabled [1, 0, 2, 3] ∧
      ¬Legal orGateEnabled [2, 0, 1, 3] := by
  decide

/-- The disjunctive gate is connected on its full occurrence set. -/
theorem orGate_connected :
    ∃ n, Path orGate.family n [0, 2, 1, 3] [1, 2, 0, 3] ∧ n ≤ 6 :=
  orGate.connected orGate_words.1 orGate_words.2.1 (by decide)

/-! ## The exclusive-or breaker

Report carrier C: reception of `2` is legal exactly when one of the
applications `0`, `1` has run. The gate is not monotone, the two
complete legal words differ in every position, and every adjacent
transposition of either is illegal. -/

/-- Applications `0` and `1`, reception `2` under an exclusive-or
guard. -/
def xorGateEnabled : Fin 3 → Finset (Fin 3) → Prop
  | 2, s => (0 ∈ s ∧ 1 ∉ s) ∨ (1 ∈ s ∧ 0 ∉ s)
  | _, _ => True

instance : ∀ x s, Decidable (xorGateEnabled x s)
  | 2, s => inferInstanceAs (Decidable ((0 ∈ s ∧ 1 ∉ s) ∨ (1 ∈ s ∧ 0 ∉ s)))
  | 0, _ => inferInstanceAs (Decidable True)
  | 1, _ => inferInstanceAs (Decidable True)

theorem xorGate_not_mono :
    ¬∀ (x : Fin 3) (s t : Finset (Fin 3)), s ⊆ t →
      xorGateEnabled x s → xorGateEnabled x t := by
  decide

/-- Of the six orders, exactly the two with the reception in the middle
are legal, and neither adjacent transposition of either is. -/
theorem xorGate_words :
    Legal xorGateEnabled [0, 2, 1] ∧ Legal xorGateEnabled [1, 2, 0] ∧
      ¬Legal xorGateEnabled [2, 0, 1] ∧ ¬Legal xorGateEnabled [0, 1, 2] ∧
      ¬Legal xorGateEnabled [2, 1, 0] ∧ ¬Legal xorGateEnabled [1, 0, 2] := by
  decide

end FiberConnectivity

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.FiberConnectivity.basicFrom_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.basicFrom_cons

/-- info: 'MinervaOrder.FiberConnectivity.BasicFrom.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.BasicFrom.nodup

/-- info: 'MinervaOrder.FiberConnectivity.Basic.nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.Basic.nodup

/-- info: 'MinervaOrder.FiberConnectivity.contract_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.contract_feasible

/-- info: 'MinervaOrder.FiberConnectivity.basicFrom_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.basicFrom_contract

/-- info: 'MinervaOrder.FiberConnectivity.basic_cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.basic_cons_iff

/-- info: 'MinervaOrder.FiberConnectivity.AdjSwap.perm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.AdjSwap.perm

/-- info: 'MinervaOrder.FiberConnectivity.AdjSwap.cons' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.AdjSwap.cons

/-- info: 'MinervaOrder.FiberConnectivity.Path.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.Path.perm

/-- info: 'MinervaOrder.FiberConnectivity.Path.basic_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.Path.basic_right

/-- info: 'MinervaOrder.FiberConnectivity.Path.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.Path.trans

/-- info: 'MinervaOrder.FiberConnectivity.Path.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.Path.cons

/-- info: 'MinervaOrder.FiberConnectivity.bubble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.bubble

/-- info: 'MinervaOrder.FiberConnectivity.toFinset_erase_of_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.toFinset_erase_of_nodup

/-- info: 'MinervaOrder.FiberConnectivity.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.connected

/-- info: 'MinervaOrder.FiberConnectivity.exists_path_of_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.exists_path_of_exists

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.feasible_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.feasible_union

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.exists_enabled_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.exists_enabled_of_mem

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.enabled_iff

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.legalFrom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.legalFrom_iff

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.legal_iff

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.connected

/-- info: 'MinervaOrder.FiberConnectivity.MonotoneGate.step_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.MonotoneGate.step_legal

/-- info: 'MinervaOrder.FiberConnectivity.orGate_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_mono

/-- info: 'MinervaOrder.FiberConnectivity.orGate_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_words

/-- info: 'MinervaOrder.FiberConnectivity.orGate_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.orGate_connected

/-- info: 'MinervaOrder.FiberConnectivity.xorGate_not_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.xorGate_not_mono

/-- info: 'MinervaOrder.FiberConnectivity.xorGate_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiberConnectivity.xorGate_words

end MinervaOrder
