import Minerva.Process.Deadlock.Encoding
import Minerva.Process.Scoped.Support

/-!
# Encoded lock programs as sources

`encode P` has unique prefix identities and unique restriction origins, so it is
a `Scoped.Source`. An input or a silent step at position `p` of thread `t` has
identity `Nat.pair t p`. The token that a release returns has output identity
`2 * Nat.pair t p + 1`, and the initial token of lock `l` has output identity
`2 * l`. Inputs, silent steps, and outputs are different kinds of prefix, so only
identities of one kind can collide. Thread indices are distinct, positions in a
thread are distinct, and `Nat.pair` is injective. Release tokens are odd and
initial tokens are even.

The run invariants of the lane then hold for every run of an encoded system:
unique remaining prefixes, a run no longer than the prefix count, fresh
allocation, and known names.

These are theorems about a model. They make no claim about a Rust source program.
-/

namespace Minerva.Process.Deadlock.Encoding

open MinervaOrder.Spine
open Minerva.Process.Scoped (Closure Environment Origin expose)

variable {L : Type*}

/-! ## Prefix identities -/

private theorem mem_thread_prefixes {n : ℕ} {chan : L → Fin n} {t p : ℕ}
    {w : List (Locks.Op L)} {x : Scoped.Prefix} (hx : x ∈ (thread chan t p w).prefixes) :
    ∃ q, p ≤ q ∧ (x = .input ⟨Nat.pair t q⟩ ∨ x = .silent ⟨Nat.pair t q⟩ ∨
      x = .output ⟨2 * Nat.pair t q + 1⟩) := by
  induction w generalizing n chan p with
  | nil => simp [thread, Scoped.Process.prefixes] at hx
  | cons op rest ih =>
    cases op with
    | acquire l =>
      simp only [thread, Scoped.Process.prefixes, Multiset.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨p, le_rfl, Or.inl rfl⟩
      · obtain ⟨q, hq, h⟩ := ih hx
        exact ⟨q, by omega, h⟩
    | release l =>
      simp only [thread, Scoped.Process.prefixes, Multiset.mem_cons, Multiset.mem_add,
        Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨p, le_rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨p, le_rfl, Or.inr (Or.inr rfl)⟩
      · obtain ⟨q, hq, h⟩ := ih hx
        exact ⟨q, by omega, h⟩

private theorem thread_prefixes_nodup {n : ℕ} (chan : L → Fin n) (t p : ℕ)
    (w : List (Locks.Op L)) : (thread chan t p w).prefixes.Nodup := by
  induction w generalizing n chan p with
  | nil => simp [thread, Scoped.Process.prefixes]
  | cons op rest ih =>
    cases op with
    | acquire l =>
      simp only [thread, Scoped.Process.prefixes]
      refine Multiset.nodup_cons.mpr ⟨fun hmem => ?_, ih _ _⟩
      obtain ⟨q, hq, h⟩ := mem_thread_prefixes hmem
      rcases h with h | h | h <;> simp [Nat.pair_eq_pair] at h
      omega
    | release l =>
      simp only [thread, Scoped.Process.prefixes, Multiset.cons_add, zero_add]
      refine Multiset.nodup_cons.mpr ⟨fun hmem => ?_, Multiset.nodup_cons.mpr
        ⟨fun hmem => ?_, ih _ _⟩⟩
      · rcases Multiset.mem_cons.mp hmem with h | hmem
        · cases h
        · obtain ⟨q, hq, h⟩ := mem_thread_prefixes hmem
          rcases h with h | h | h <;> simp [Nat.pair_eq_pair] at h
          omega
      · obtain ⟨q, hq, h⟩ := mem_thread_prefixes hmem
        rcases h with h | h | h <;> simp [Nat.pair_eq_pair] at h
        omega

private theorem nodup_finset_sum {ι α : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset α) (hnodup : ∀ i ∈ s, (f i).Nodup)
    (hdisjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (∑ i ∈ s, f i).Nodup := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.nodup_add]
    refine ⟨hnodup a (Finset.mem_insert_self a s),
      ih (fun i hi => hnodup i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hdisjoint i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij), ?_⟩
    refine Multiset.disjoint_left.mpr fun hx hsum => ?_
    obtain ⟨j, hj, hxj⟩ := Multiset.mem_sum.mp hsum
    exact Multiset.disjoint_left.mp (hdisjoint a (Finset.mem_insert_self a s) j
      (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) hx hxj

private theorem restrictLocks_prefixes (k : ℕ) (p : Scoped.Process k) :
    (restrictLocks k p).prefixes = p.prefixes := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [restrictLocks, ih]
    rfl

private theorem parallelAll_prefixes {n : ℕ} (ps : List (Scoped.Process n)) :
    (parallelAll ps).prefixes = (ps.map Scoped.Process.prefixes).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [parallelAll, Scoped.Process.prefixes, ih, List.map_cons,
      List.sum_cons]

/-- The prefixes of `encode P`: one initial token per lock and the prefixes of each
thread. -/
theorem encode_prefixes {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) :
    (encode P).prefixes = ∑ l : Fin k, {Scoped.Prefix.output ⟨2 * l.val⟩} +
      ∑ i : Fin m, (thread Fin.rev i.val 0 (P i)).prefixes := by
  rw [encode, restrictLocks_prefixes]
  simp only [Scoped.Process.prefixes, parallelAll_prefixes, List.map_map, Function.comp_def,
    ← Fin.sum_univ_def]
  rfl

/-- The prefix identities of `encode P` are unique. -/
theorem encode_prefixes_nodup {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) :
    (encode P).prefixes.Nodup := by
  rw [encode_prefixes, Multiset.nodup_add]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_finset_sum _ _ (fun _ _ => Multiset.nodup_singleton _) ?_
    intro l _ l' _ hne
    refine Multiset.disjoint_left.mpr fun hx hx' => hne ?_
    rw [Multiset.mem_singleton] at hx hx'
    subst hx
    simp only [Scoped.Prefix.output.injEq, Scoped.OutputId.mk.injEq] at hx'
    exact Fin.ext (by omega)
  · refine nodup_finset_sum _ _ (fun i _ => thread_prefixes_nodup _ _ _ _) ?_
    intro i _ j _ hne
    refine Multiset.disjoint_left.mpr fun hx hx' => hne ?_
    obtain ⟨q, -, h⟩ := mem_thread_prefixes hx
    obtain ⟨q', -, h'⟩ := mem_thread_prefixes hx'
    apply Fin.ext
    rcases h with rfl | rfl | rfl <;> rcases h' with h' | h' | h' <;>
      simp [Nat.pair_eq_pair] at h' <;> omega
  · refine Multiset.disjoint_left.mpr fun hx hx' => ?_
    obtain ⟨l, -, hl⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.mem_singleton] at hl
    subst hl
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hx'
    obtain ⟨q, -, h⟩ := mem_thread_prefixes hi
    rcases h with h | h | h <;> simp at h
    omega

/-! ## Restriction origins -/

private theorem restrictLocks_origins (k : ℕ) (p : Scoped.Process k) :
    (restrictLocks k p).origins = ↑((List.range k).map Origin.mk) + p.origins := by
  induction k with
  | zero => simp [restrictLocks]
  | succ k ih =>
    rw [restrictLocks, ih, List.range_succ, List.map_append, ← Multiset.coe_add]
    simp [Scoped.Process.origins, add_assoc]

private theorem thread_origins {n : ℕ} (chan : L → Fin n) (t p : ℕ) (w : List (Locks.Op L)) :
    (thread chan t p w).origins = 0 := by
  induction w generalizing n chan p with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp [thread, Scoped.Process.origins, ih]

private theorem parallelAll_origins {n : ℕ} (ps : List (Scoped.Process n))
    (h : ∀ p ∈ ps, p.origins = 0) : (parallelAll ps).origins = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [parallelAll, Scoped.Process.origins, h p (List.mem_cons_self ..),
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), add_zero]

/-- The restriction origins of `encode P` are the lock origins, each once. -/
theorem encode_origins_nodup {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) :
    (encode P).origins.Nodup := by
  rw [encode, restrictLocks_origins]
  have hbody : (Scoped.Process.parallel
      (parallelAll ((List.finRange k).map fun l =>
        Scoped.Process.output ⟨2 * l.val⟩ l.rev l.rev .zero))
      (parallelAll ((List.finRange m).map fun i => thread Fin.rev i.val 0 (P i)))).origins =
        0 := by
    simp only [Scoped.Process.origins]
    rw [parallelAll_origins _ (by simp [Scoped.Process.origins]),
      parallelAll_origins _ (by simp [thread_origins])]
    rfl
  rw [hbody, add_zero, Multiset.coe_nodup]
  exact (List.nodup_range).map fun _ _ h => congrArg Origin.index h

/-! ## The source and its run invariants -/

/-- `encode P` as a closed source. -/
def encodeSource {k m : ℕ} (P : Fin m → List (Locks.Op (Fin k))) : Scoped.Source where
  process := encode P
  prefixes_unique := encode_prefixes_nodup P
  origins_unique := encode_origins_nodup P

variable {k m : ℕ} {P : Fin m → List (Locks.Op (Fin k))} {σ : Scoped.State}
  {word : List Scoped.Action}

/-- The initial state of the source is the encoded root. -/
theorem encodeSource_initial (P : Fin m → List (Locks.Op (Fin k))) :
    (encodeSource P).initial = expose (encode P) Fin.elim0 :=
  rfl

/-- The lane's run invariants hold for every run of an encoded system. -/
theorem encode_run_invariants
    (path : Scoped.system.Path word (expose (encode P) Fin.elim0) σ) :
    σ.prefixes.Nodup ∧ (Scoped.consumed word).Nodup ∧
      Disjoint σ.prefixes (Scoped.consumed word) ∧ σ.originInventory = (encode P).origins ∧
      σ.allocated.Nodup ∧ word.length ≤ (encode P).prefixes.card :=
  (encodeSource P).run_invariants path

/-- Every step consumes prefixes, so a run is no longer than the prefix count. -/
theorem encode_run_length (path : Scoped.system.Path word (expose (encode P) Fin.elim0) σ) :
    word.length ≤ (encode P).prefixes.card :=
  ((encodeSource P).run_invariants path).2.2.2.2.2

/-- A run allocates only names that are fresh at the root. -/
theorem encode_run_fresh (path : Scoped.system.Path word (expose (encode P) Fin.elim0) σ) :
    ∃ fresh, σ.allocated = (expose (encode P) Fin.elim0).allocated + fresh ∧
      Disjoint (expose (encode P) Fin.elim0).allocated fresh :=
  Scoped.path_allocated_fresh path
    ((Scoped.expose_origin_inventory (encode P) Fin.elim0).symm ▸ encode_origins_nodup P)

/-- Every name in an active closure of a run belongs to the allocation history. -/
theorem encode_run_known (path : Scoped.system.Path word (expose (encode P) Fin.elim0) σ) :
    σ.Known :=
  (encodeSource P).run_known path

end Minerva.Process.Deadlock.Encoding

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_prefixes

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_prefixes_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_prefixes_nodup

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_origins_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_origins_nodup

/-- info: 'Minerva.Process.Deadlock.Encoding.encodeSource_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encodeSource_initial

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_run_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_run_invariants

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_run_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_run_length

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_run_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_run_fresh

/-- info: 'Minerva.Process.Deadlock.Encoding.encode_run_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Encoding.encode_run_known
