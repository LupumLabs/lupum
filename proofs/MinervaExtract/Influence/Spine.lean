/- The spine at the generated reach-set walker (S830).

`MinervaOrder.Spine` proves that a closed presentation is a bisimulation onto a finite
table and that every exact answer's evidence follows the polarity of the question: a
path certifies reachability, a complete local table certifies terminality, a
bisimulation certifies equivalence, and a ranked spoiler tree certifies its absence.
`Influence.Declared` proves that the generated `post` denotes the one-round reach set.
This module composes the two. The generated walker over a declared list of relations is
a labelled transition system on machine words; the semantic reach-set system of the
declared alphabet is its bisimilar image under the encoding of station sets
(`bisimulation`). Paths, reachability, and every Hennessy–Milner formula transport
(`path_encodes`, `reach_semantic`, `reach_generated`, `sat_iff`).

The polarity rule then reads at the generated code. The adversarial switching horizon of
a declared set is a universal quantity over words; its exact value is a search the crate
refuses. Its lower bound is existential: one word. When every member passes the shipped
strong-connectivity decision, the shipped `horizon` of the rounds read from any word is a
checked lower bound on the switching horizon, and the upper bound `n - 1` is the theorem
(`horizon_le_switchingHorizon`).

Everything here is word-level. The claims remain relative to translation adequacy; no
external model enters. -/
import Influence.Declared
import MinervaOrder.Spine
import MinervaOrder.SpineInstances

open Aeneas Aeneas.Std Result
open minerva
open MinervaOrder.Spine MinervaOrder.TemporalExchange MinervaOrder.DeclaredSet

namespace Influence.Spine

/-- The generated walker over a declared list: letter `a` applies the generated `post`
with the `a`-th relation. -/
def generated (L : List Rel) : LTS Std.U64 (Fin L.length) :=
  ⟨fun m a m' => minerva.metis.influence.Influence.post L[a.val] m = ok m'⟩

/-- The semantic reach-set system of the declared alphabet. -/
def semantic {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) :
    LTS (Finset (Fin n)) (Fin L.length) :=
  ReachSet.system (Declared.alphabet L h)

/-- Encoding a station set is a bisimulation from the generated walker to the semantic
reach-set system. -/
theorem bisimulation {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) :
    Bisimulation (generated L) (semantic L h) fun m X => Declared.Encodes X m := by
  constructor
  · intro m X hm a m' hstep
    obtain ⟨Y, hY, hYenc⟩ := Declared.post_image (h _ (List.getElem_mem a.2)) hm
    have hmY : m' = Y := ok.inj (hstep.symm.trans hY)
    subst hmY
    exact ⟨image (Declared.alphabet L h a) X, rfl, hYenc⟩
  · intro X m hm a Y hY
    obtain ⟨m', hm', henc⟩ := Declared.post_image (h _ (List.getElem_mem a.2)) hm
    subst hY
    exact ⟨m', hm', henc⟩

/-- A generated path from an encoded set reads the word into the iterated image. -/
theorem path_encodes {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) {X : Finset (Fin n)}
    {m m' : Std.U64} (hm : Declared.Encodes X m) {w : List (Fin L.length)}
    (hw : (generated L).Path w m m') :
    Declared.Encodes (iterImage (w.map (Declared.alphabet L h)) X) m' := by
  obtain ⟨Y, hY, henc⟩ := (bisimulation L h).1.path hm hw
  rwa [(ReachSet.path_iff _ _ _ _).mp hY] at henc

/-- Generated reachability from an encoded set is semantic reachability. -/
theorem reach_semantic {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) {X : Finset (Fin n)}
    {m m' : Std.U64} (hm : Declared.Encodes X m) (hr : (generated L).Reach m m') :
    ∃ Y, (semantic L h).Reach X Y ∧ Declared.Encodes Y m' :=
  (bisimulation L h).1.reach hm hr

/-- Semantic reachability lifts to the generated walker. -/
theorem reach_generated {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) {X Y : Finset (Fin n)}
    {m : Std.U64} (hm : Declared.Encodes X m) (hr : (semantic L h).Reach X Y) :
    ∃ m', (generated L).Reach m m' ∧ Declared.Encodes Y m' :=
  (bisimulation L h).2.reach hm hr

/-- Every Hennessy–Milner formula is decided on the generated walker exactly as on the
semantic system. -/
theorem sat_iff {n : ℕ} (L : List Rel) (h : ∀ R ∈ L, WF n R) {X : Finset (Fin n)}
    {m : Std.U64} (hm : Declared.Encodes X m) (φ : Formula (Fin L.length)) :
    Sat (generated L) m φ ↔ Sat (semantic L h) X φ :=
  (bisimulation L h).sat_iff hm φ

/-- The generated product decides path existence: bit `u` of row `v` is set exactly when a
path of the edge system reads the declared rounds from `u` to `v`. -/
theorem product_path {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R) :
    ∃ P : Rel, minerva.metis.influence.Influence.product stations rounds = ok (some P) ∧
      ∀ u v : Fin n, reads P v.val u.val ↔ (Rounds.system).Path (graphsOf rounds.val hwf) u v := by
  obtain ⟨P, hP, _, hreads⟩ := product_eq hpos hle stations hs rounds hwf
  refine ⟨P, hP, fun u v => ?_⟩
  rw [hreads u.val v.val u.2 v.2, ← product_graphsOf rounds.val hwf u v, Rounds.product_iff_path]

/-- The shipped completeness of the product is path completeness: every pair of stations is
joined by a path reading the declared rounds. -/
theorem product_complete_path {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Rel) (hwf : ∀ R ∈ rounds.val, WF n R) :
    ∃ P : Rel, ∃ b : Bool,
      minerva.metis.influence.Influence.product stations rounds = ok (some P) ∧
      minerva.metis.influence.Influence.is_complete P = ok b ∧
      (b = true ↔ ∀ u v : Fin n, (Rounds.system).Path (graphsOf rounds.val hwf) u v) := by
  obtain ⟨P, hP, hPwf, hreads⟩ := product_eq hpos hle stations hs rounds hwf
  obtain ⟨b, hb, hbiff⟩ := is_complete_eq hPwf
  refine ⟨P, b, hP, hb, ?_⟩
  rw [hbiff]
  constructor
  · intro hall u v
    rw [← Rounds.product_iff_path, product_graphsOf rounds.val hwf u v,
      ← hreads u.val v.val u.2 v.2]
    exact hall v.val u.val v.2 u.2
  · intro hall v u hv hu
    have := hall ⟨u, hu⟩ ⟨v, hv⟩
    rw [← Rounds.product_iff_path, product_graphsOf rounds.val hwf, ← hreads u v hu hv] at this
    exact this

/-- The generated graphs of a word's rounds are the word read through the alphabet. -/
theorem graphsOf_map {n : ℕ} (L : List Rel) (hwf : ∀ R ∈ L, WF n R)
    (w : List (Fin L.length)) (h : ∀ R ∈ w.map (fun a => L[a.val]), WF n R) :
    graphsOf (w.map fun a => L[a.val]) h = w.map (Declared.alphabet L hwf) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, graphsOf]
    rw [ih]
    rfl

/-- The shipped horizon of any declared word is a checked lower bound on the adversarial
switching horizon: when every member passes the shipped strong-connectivity decision and
the generated `horizon` of the rounds read from a word answers `some k`, the switching
horizon of the declared alphabet is at least `k`, and it is at most `n - 1`. -/
theorem horizon_le_switchingHorizon {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64)
    (stations : Std.Usize) (hs : stations.val = n) (set : Slice Rel)
    (hwf : ∀ R ∈ set.val, WF n R)
    (hall : ∀ R ∈ set.val, minerva.metis.influence.Influence.is_strongly_connected R = ok true)
    (α : ℕ → Fin set.val.length) (t : ℕ) (rounds : Slice Rel)
    (hrounds : rounds.val = (List.range t).map fun j => set.val[(α j).val])
    {k : Std.Usize}
    (hk : minerva.metis.influence.Influence.horizon stations rounds = ok (some k)) :
    k.val ≤ switchingHorizon (Declared.alphabet set.val hwf) ∧
      switchingHorizon (Declared.alphabet set.val hwf) ≤ n - 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hwf' : ∀ R ∈ rounds.val, WF n R := by
    intro R hR
    rw [hrounds] at hR
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hR
    exact hwf _ (List.getElem_mem _)
  have hsc : AllSC (Declared.alphabet set.val hwf) := (Declared.members_sc_uniform set hwf).mp hall
  obtain ⟨out, hout, hspec⟩ := horizon_agreement hpos hle stations hs rounds hwf' ℕ ⟨0, 1, by omega⟩
  rw [hk] at hout
  obtain rfl := ok.inj hout
  obtain ⟨hlen, _, hbefore⟩ := hspec
  have hgraphs : graphsOf rounds.val hwf' =
      prefixList (Declared.alphabet set.val hwf ∘ α) t := by
    have hlist : rounds.val = ((List.range t).map α).map fun a => set.val[a.val] := by
      rw [hrounds, List.map_map]
      rfl
    rw [show graphsOf rounds.val hwf' =
        graphsOf (((List.range t).map α).map fun a => set.val[a.val]) (hlist ▸ hwf') from by
      congr 1]
    rw [graphsOf_map set.val hwf]
    simp [prefixList, segment, List.map_map, Function.comp_def]
  refine ⟨?_, (switchingHorizon_le _).trans (by simp)⟩
  by_contra hlt
  push Not at hlt
  have hH : switchingHorizon (Declared.alphabet set.val hwf) < k.val := hlt
  have hnot := hbefore _ hH
  rw [agreesBy_iff ⟨0, 1, by omega⟩, hgraphs] at hnot
  apply hnot
  have htake : (prefixList (Declared.alphabet set.val hwf ∘ α) t).take
      (switchingHorizon (Declared.alphabet set.val hwf)) =
      prefixList (Declared.alphabet set.val hwf ∘ α)
        (switchingHorizon (Declared.alphabet set.val hwf)) := by
    have hle' : switchingHorizon (Declared.alphabet set.val hwf) ≤ t := by
      rw [hrounds] at hlen
      simp only [List.length_map, List.length_range] at hlen
      omega
    simp only [prefixList, segment]
    rw [← List.map_take, List.take_range, min_eq_left hle']
  rw [htake]
  exact complete_of_switchingHorizon hsc α

/-! ## Axiom footprints -/

/-- info: 'Influence.Spine.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.bisimulation
/-- info: 'Influence.Spine.path_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.path_encodes
/-- info: 'Influence.Spine.reach_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.reach_semantic
/-- info: 'Influence.Spine.reach_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.reach_generated
/-- info: 'Influence.Spine.sat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.sat_iff
/-- info: 'Influence.Spine.product_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.product_path
/-- info: 'Influence.Spine.product_complete_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.product_complete_path
/-- info: 'Influence.Spine.graphsOf_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.graphsOf_map
/-- info: 'Influence.Spine.horizon_le_switchingHorizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Spine.horizon_le_switchingHorizon

end Influence.Spine
