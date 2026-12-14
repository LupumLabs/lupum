import MinervaOrder.Spine
import MinervaOrder.KnowledgeCore
import MinervaOrder.FairClosure
import MinervaOrder.DeclaredSet
import MinervaOrder.MedianFamily
import MinervaOrder.FiberConnectivity
import MinervaOrder.CanonicalWords
import MinervaOrder.ConfigurationFamily

/-!
# The spine, instantiated (S830)

Seven modules of this lane carry a transition system or its refinement frame in their
own vocabulary. This module states each as an instance of `MinervaOrder.Spine.LTS` and
proves the instance exact. No existing declaration changes; every theorem below is an
equation or an equivalence between a module's own relation and the spine's `Path`,
`Reach`, `Terminal`, `interior`, or `Persistent` on the named system.

What the module owns:

* the knowledge core: the interior of the spine is the core over reachability, and
  persistence is stability (`interior_eq_core`, `persistent_iff_stable`), both by
  definition;
* fair closure: firing a word is a labelled path in the station system
  (`FairClosure.path_iff`), the seed's reachable cone is the spine's reachability
  (`FairClosure.reachable_iff`), strict reduction is reachability in the strict system
  (`FairClosure.reduces_eq`), and a common fixed point is a terminal state of it
  (`FairClosure.commonFixed_iff_terminal`);
* declared sets: the reach-set system steps by the image of a letter's graph, a word's
  path ends at the iterated image (`ReachSet.path_iff`), and the reach set after `t`
  declared rounds is the endpoint of the path reading the first `t` letters
  (`ReachSet.reachAt_path`);
* the temporal product: a round graph is a label of the edge system, and the one-hop
  product of a declared sequence is its path relation reading the sequence
  (`Rounds.product_iff_path`);
* median geometry: the counted Hamming reach is a labelled path of that length from a
  member (`Hamming.reach_iff`);
* fiber connectivity and canonical words: the counted swap path and the counted
  decreasing chain are labelled paths of that length (`Swap.path_iff`, `Dec.path_iff`),
  and the inversion count decreases along every decreasing step (`Dec.inversions_lt`);
* configuration families: the run-attainable members are exactly the states reachable
  from the empty configuration in the run system, once the root is a member
  (`Run.mem_reach_iff`).

Non-claims. No module is migrated onto the spine; each keeps its declarations, and the
instance theorems are the citations a later migration would use. No potential, attractor,
or game of a module is restated here beyond the inversion decrease.
-/

namespace MinervaOrder.Spine

universe u v

/-! ## The knowledge core -/

section Core

variable {S : Type u} {A : Type v} (T : LTS S A) (P : S → Prop)

/-- The spine's interior is the knowledge core over reachability. -/
theorem interior_eq_core : T.interior P = core T.Reach P := rfl

/-- The spine's persistence is stability along reachability. -/
theorem persistent_iff_stable : T.Persistent P ↔ Stable T.Reach P := Iff.rfl

end Core

/-! ## Fair closure -/

namespace FairClosure

open MinervaOrder.FairClosure

variable {ι : Type u} {α : Type v}

/-- The station system: every station is a label, every firing a step. -/
def system (U : ι → α → α) : LTS α ι := ⟨fun x i y => U i x = y⟩

/-- The strict system: only firings that change the state. -/
def strict (U : ι → α → α) : LTS α ι := ⟨fun x i y => U i x ≠ x ∧ U i x = y⟩

/-- Firing a word is reading it along a path. -/
theorem path_iff (U : ι → α → α) (w : List ι) (a x : α) :
    (system U).Path w a x ↔ stepWord U w a = x := by
  induction w generalizing a with
  | nil => simp [LTS.Path.nil_iff]
  | cons i w ih =>
    rw [LTS.Path.cons_iff, stepWord_cons]
    constructor
    · rintro ⟨b, rfl, hb⟩
      exact (ih _).mp hb
    · intro h
      exact ⟨U i a, rfl, (ih _).mpr h⟩

/-- The seed's reachable cone is the spine's reachability. -/
theorem reachable_iff (U : ι → α → α) (a x : α) : Reachable U a x ↔ (system U).Reach a x := by
  rw [LTS.reach_iff_path]
  exact exists_congr fun w => (path_iff U w a x).symm

/-- Strict reduction is reachability in the strict system. -/
theorem reduces_eq (U : ι → α → α) : Reduces U = (strict U).Reach := rfl

/-- A common fixed point is a terminal state of the strict system. -/
theorem commonFixed_iff_terminal (U : ι → α → α) (x : α) :
    CommonFixed U x ↔ (strict U).Terminal x := by
  constructor
  · rintro h i y ⟨hne, _⟩
    exact hne (h i)
  · intro h i
    by_contra hne
    exact h i (U i x) ⟨hne, rfl⟩

end FairClosure

/-! ## Declared sets -/

namespace ReachSet

open MinervaOrder.TemporalExchange MinervaOrder.DeclaredSet

variable {ι : Type u} {A : Type v} [DecidableEq ι] [Fintype ι]

/-- The reach-set system: a letter applies the image of its graph. -/
def system (rel : A → Graph ι) : LTS (Finset ι) A := ⟨fun X a Y => Y = image (rel a) X⟩

/-- A word's path ends at the iterated image. -/
theorem path_iff (rel : A → Graph ι) (w : List A) (X Y : Finset ι) :
    (system rel).Path w X Y ↔ Y = iterImage (w.map rel) X := by
  induction w generalizing X with
  | nil => simp [LTS.Path.nil_iff, eq_comm]
  | cons a w ih =>
    rw [LTS.Path.cons_iff, List.map_cons, iterImage_cons]
    constructor
    · rintro ⟨Z, rfl, hZ⟩
      exact (ih _).mp hZ
    · intro h
      exact ⟨_, rfl, (ih _).mpr h⟩

/-- The reach set after `t` declared rounds is the endpoint of the path reading the first
`t` letters. -/
theorem reachAt_path (rel : A → Graph ι) (α : ℕ → A) (p : ι) (t : ℕ) :
    (system rel).Path ((List.range t).map α) {p} (reachAt rel α p t) := by
  rw [path_iff]
  simp [reachAt, prefixList, segment, List.map_map, Function.comp_def]

end ReachSet

/-! ## The temporal product -/

namespace Rounds

open MinervaOrder.TemporalExchange

variable {ι : Type u}

/-- The edge system: a round graph is a label, an edge a step. -/
def system : LTS ι (Graph ι) := ⟨fun u G v => Edge G u v⟩

/-- The one-hop temporal product is the path relation reading the declared rounds. -/
theorem product_iff_path (Gs : List (Graph ι)) (u v : ι) :
    product Gs u v ↔ (system (ι := ι)).Path Gs u v := by
  induction Gs generalizing u with
  | nil => simp [LTS.Path.nil_iff]
  | cons G Gs ih =>
    rw [product_cons, LTS.Path.cons_iff]
    exact exists_congr fun z => and_congr Iff.rfl (ih z)

end Rounds

/-! ## Median geometry -/

namespace Hamming

open MinervaOrder.MedianFamily MinervaOrder.FloorFamily

variable {α : Type u} [DecidableEq α]

/-- The Hamming system of a family: one-event differences between members. -/
def system (C : Family α) : LTS (Finset α) Unit := ⟨fun x _ y => MedianFamily.Step C x y⟩

theorem Reach.head {C : Family α} {n : ℕ} {x y z : Finset α} (h : MedianFamily.Step C x y)
    (p : MedianFamily.Reach C n y z) : MedianFamily.Reach C (n + 1) x z := by
  induction p with
  | refl _ => exact MedianFamily.Reach.tail (MedianFamily.Reach.refl h.1) h
  | tail _ s ih => exact MedianFamily.Reach.tail (ih h) s

/-- The counted reach is a path of that length from a member. -/
theorem reach_iff (C : Family α) (n : ℕ) (x y : Finset α) :
    MedianFamily.Reach C n x y ↔ x ∈ C ∧ ∃ w : List Unit, w.length = n ∧ (system C).Path w x y := by
  constructor
  · intro p
    induction p with
    | refl hx => exact ⟨hx, [], rfl, LTS.Path.nil _⟩
    | tail _ s ih =>
      obtain ⟨hx, w, rfl, hw⟩ := ih
      exact ⟨hx, w ++ [()], by simp, hw.snoc s⟩
  · rintro ⟨hx, w, rfl, hw⟩
    induction hw with
    | nil p => exact MedianFamily.Reach.refl hx
    | cons h _ ih =>
      rw [List.length_cons]
      exact Reach.head h (ih h.2.1)

end Hamming

/-! ## Fiber connectivity -/

namespace Swap

open MinervaOrder.FiberConnectivity

variable {α : Type u} [DecidableEq α]

/-- The swap system of a union-closed family: adjacent transpositions between basic words. -/
def system (F : UnionClosed α) : LTS (List α) Unit := ⟨fun w _ w' => FiberConnectivity.Step F w w'⟩

/-- The counted swap path is a path of that length. -/
theorem path_iff (F : UnionClosed α) (n : ℕ) (w w' : List α) :
    FiberConnectivity.Path F n w w' ↔ ∃ v : List Unit, v.length = n ∧ (system F).Path v w w' := by
  constructor
  · intro p
    induction p with
    | refl w => exact ⟨[], rfl, LTS.Path.nil w⟩
    | tail _ s ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      exact ⟨v ++ [()], by simp, hv.snoc s⟩
  · rintro ⟨v, rfl, hv⟩
    induction hv with
    | nil w => exact FiberConnectivity.Path.refl w
    | cons h _ ih =>
      rw [List.length_cons, Nat.add_comm]
      exact FiberConnectivity.Path.trans
        (FiberConnectivity.Path.tail (FiberConnectivity.Path.refl _) h) ih

end Swap

/-! ## Canonical words -/

namespace Dec

open MinervaOrder.FiberConnectivity MinervaOrder.CanonicalWords

variable {α : Type u} [DecidableEq α]

/-- The decreasing system towards a target: swap steps that lower the inversion count. -/
def system (F : UnionClosed α) (t : List α) : LTS (List α) Unit :=
  ⟨fun w _ w' => CanonicalWords.Dec F t w w'⟩

theorem DecPath.head {F : UnionClosed α} {t : List α} {n : ℕ} {w w' w'' : List α}
    (h : CanonicalWords.Dec F t w w') (p : CanonicalWords.DecPath F t n w' w'') :
    CanonicalWords.DecPath F t (n + 1) w w'' := by
  induction p with
  | refl _ => exact CanonicalWords.DecPath.tail (CanonicalWords.DecPath.refl _) h
  | tail _ s ih => exact CanonicalWords.DecPath.tail (ih h) s

/-- The counted decreasing chain is a path of that length. -/
theorem path_iff (F : UnionClosed α) (t : List α) (n : ℕ) (w w' : List α) :
    CanonicalWords.DecPath F t n w w' ↔
      ∃ v : List Unit, v.length = n ∧ (system F t).Path v w w' := by
  constructor
  · intro p
    induction p with
    | refl w => exact ⟨[], rfl, LTS.Path.nil w⟩
    | tail _ s ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      exact ⟨v ++ [()], by simp, hv.snoc s⟩
  · rintro ⟨v, rfl, hv⟩
    induction hv with
    | nil w => exact CanonicalWords.DecPath.refl w
    | cons h _ ih =>
      rw [List.length_cons]
      exact DecPath.head h ih

/-- The inversion count is a potential on the decreasing system. -/
theorem inversions_lt {F : UnionClosed α} {t w w' : List α} (h : (system F t).step w () w') :
    inversions w' t < inversions w t := by
  have := h.2
  omega

end Dec

/-! ## Configuration families -/

namespace Run

open MinervaOrder.ConfigurationFamily MinervaOrder.FloorFamily

variable {α : Type u} [DecidableEq α]

/-- The run system of a family: add one absent event and land on a member. -/
def system (C : Family α) : LTS (Finset α) α :=
  ⟨fun x e y => e ∉ x ∧ y = insert e x ∧ y ∈ C⟩

/-- A run is a path from the empty configuration to its own event set. -/
theorem path_of_isRun {C : Family α} {w : List α} (h : IsRun C w) :
    (system C).Path w ∅ w.toFinset := by
  induction w using List.reverseRecOn with
  | nil => exact LTS.Path.nil ∅
  | append_singleton w e ih =>
    refine (ih (isRun_of_concat h)).snoc ⟨?_, ?_, run_toFinset_mem h⟩
    · simpa using notMem_of_isRun_concat h
    · ext a
      simp

/-- Along a path of the run system, every state is the source joined with the prefix read,
the word repeats no event, no event is in the source, and every nonempty prefix state is
a member. -/
theorem path_spec {C : Family α} {w : List α} {x y : Finset α} (h : (system C).Path w x y) :
    y = x ∪ w.toFinset ∧ w.Nodup ∧ (∀ e ∈ w, e ∉ x) ∧
      ∀ k, 0 < k → k ≤ w.length → x ∪ (w.take k).toFinset ∈ C := by
  induction h with
  | nil p => exact ⟨by simp, List.nodup_nil, by simp, fun k hk hk' => by simp at hk'; omega⟩
  | @cons e p z r w hs _ ih =>
    obtain ⟨he, rfl, hz⟩ := hs
    obtain ⟨rfl, hnd, hnot, hpre⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    · refine List.nodup_cons.mpr ⟨fun hew => hnot e hew (Finset.mem_insert_self e p), hnd⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact he
      · exact fun hap => hnot a ha (Finset.mem_insert_of_mem hap)
    · intro k hk hk'
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.take_succ_cons, List.toFinset_cons]
      have : p ∪ insert e (w.take k).toFinset = insert e p ∪ (w.take k).toFinset := by
        ext a
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [this]
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using hz
      · exact hpre k hpos (by simpa using hk')

/-- A path from the empty configuration is a run when the root is a member. -/
theorem isRun_of_path {C : Family α} {w : List α} {y : Finset α} (hroot : ∅ ∈ C)
    (h : (system C).Path w ∅ y) : IsRun C w ∧ w.toFinset = y := by
  obtain ⟨rfl, hnd, _, hpre⟩ := path_spec h
  refine ⟨⟨hnd, fun k => ?_⟩, by simp⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simpa using hroot
  · rcases le_or_gt k w.length with hle | hgt
    · simpa using hpre k hpos hle
    · rw [List.take_of_length_le hgt.le]
      rcases Nat.eq_zero_or_pos w.length with hz | hlen
      · rw [List.eq_nil_of_length_eq_zero hz]
        simpa using hroot
      · simpa using hpre w.length hlen le_rfl

/-- The run-attainable members are exactly the states reachable from the empty
configuration in the run system, once the root is a member. -/
theorem mem_reach_iff (C : Family α) (x : Finset α) :
    x ∈ reach C ↔ ∅ ∈ C ∧ (system C).Reach ∅ x := by
  rw [ConfigurationFamily.mem_reach_iff, LTS.reach_iff_path]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw.2 0, w, path_of_isRun hw⟩
  · rintro ⟨hroot, w, hw⟩
    exact ⟨w, isRun_of_path hroot hw⟩

end Run

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.Spine.interior_eq_core' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.interior_eq_core
/-- info: 'MinervaOrder.Spine.persistent_iff_stable' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.persistent_iff_stable
/-- info: 'MinervaOrder.Spine.FairClosure.path_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.FairClosure.path_iff
/-- info: 'MinervaOrder.Spine.FairClosure.reachable_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.FairClosure.reachable_iff
/-- info: 'MinervaOrder.Spine.FairClosure.reduces_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.FairClosure.reduces_eq
/-- info: 'MinervaOrder.Spine.FairClosure.commonFixed_iff_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.FairClosure.commonFixed_iff_terminal
/-- info: 'MinervaOrder.Spine.ReachSet.path_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReachSet.path_iff
/-- info: 'MinervaOrder.Spine.ReachSet.reachAt_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReachSet.reachAt_path
/-- info: 'MinervaOrder.Spine.Rounds.product_iff_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Rounds.product_iff_path
/-- info: 'MinervaOrder.Spine.Hamming.Reach.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Hamming.Reach.head
/-- info: 'MinervaOrder.Spine.Hamming.reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Hamming.reach_iff
/-- info: 'MinervaOrder.Spine.Swap.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Swap.path_iff
/-- info: 'MinervaOrder.Spine.Dec.DecPath.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Dec.DecPath.head
/-- info: 'MinervaOrder.Spine.Dec.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Dec.path_iff
/-- info: 'MinervaOrder.Spine.Dec.inversions_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Dec.inversions_lt
/-- info: 'MinervaOrder.Spine.Run.path_of_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Run.path_of_isRun
/-- info: 'MinervaOrder.Spine.Run.path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Run.path_spec
/-- info: 'MinervaOrder.Spine.Run.isRun_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Run.isRun_of_path
/-- info: 'MinervaOrder.Spine.Run.mem_reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Run.mem_reach_iff

end MinervaOrder.Spine
