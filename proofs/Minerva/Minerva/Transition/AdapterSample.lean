import Minerva.Transition.AdapterQuotient

set_option autoImplicit false

/-!
# Case splits over partial samples bound every completing machine

A sample labels some words over `{0, 1}` of length at most `L` with an output bit and leaves
the others free. A Moore machine completes the sample when its output after each labelled word
is the label. A case split on the machine's outputs at chosen words, with a pairwise separated
set of `k` words at each leaf under the labels of its branch, proves that every completing
machine has at least `k` memories.

The profile level of `AdapterQuotient` (binary cuts `Bool ⊕ Empty`, one view, one private
value, binary encodings, outputs read by `Separation.outAt`):

* `words n`: the words of length `n`, in binary order; `differ a b`: both labels defined and
  different;
* `ProfileSample`: a label or `none` for each word; `Completes T i L f`: the output of `T`
  after each word of length at most `L` that `f` labels is its label;
* `sampleSep L f u v`: some suffix `x` with `|x| ≤ L - max |u| |v|` gives defined, different
  labels at `u ++ x` and `v ++ x`; `pairwiseSep L f ws`: each earlier word of `ws` is
  separated from each later one;
* `SampleSplit`: a leaf lists words, a node names a word and has a child per output bit;
  `update f w b` relabels `w` with `b`; `SampleSplit.check L k t f`: every leaf holds at
  least `k` words of length at most `L`, pairwise separated under the labels of its branch,
  where a node on `w` gives its children `update f w false` and `update f w true`.
  Executable: `decide` and `#eval` run it;
* `separates_of_sample`: words that are pairwise separated in a sample that `T` completes are
  separated by `T` (`Transducer.Separates`): a separating suffix stays within depth `L`, so
  `T` gives the two labels after the two words;
* `check_sound`: an accepted split bounds every completing machine, `k ≤ Fintype.card Mem`.
  By induction on the split. At a node on `w`, `T` completes `update f w b` for its own
  output `b` at `w`, so the branch of `b` applies. At a leaf, `separates_of_sample` and
  `Transducer.Separates.card_le` give `k` distinct memories. This is the argument of
  `CaseSplit.Certifies.le`, with the leaf separation computed from the sample. Neither step
  uses the length bounds on the words of a split.

Pins (`AdapterSampleExamples`): a depth-three core at 4 and a certificate of 82 leaves for
x1 xor x4 at depth 4 at 5, both by kernel evaluation of `check`.

Credit. The separated-set bound is the pigeonhole clique bound, in print: Puri and Gu 1993,
TCAD 12(6), §4.1 (cited); Heule and Verwer 2010, ICGI, §3 (cited); n-dissimilarity, Dwork and
Stockmeyer 1989, on slide 11 of Shallit's automaticity slides (cited at the slide). The
no-free-word fact (on a sample with no free word of length at most `L`, the largest
separated set is the minimum) is Kaneps and Freivalds 1990, on slide 12 of Shallit's slides
(cited at the slide; the original not opened, reported); for Mealy machines, Angluin 1976,
Thm. 2 and Algorithm A (reported). The case-split form was not found in print; the nearest
are branch-local bounds (Kam et al. 1993, §7.3, reported). Ours; mechanized here.

Non-claims. Completeness of the checker is not proved: that some split is accepted at `k`
when no machine with fewer than `k` memories completes the sample. It needs the no-free-word
theorem at the sample level, which is not in Lean. No bound on the size of a split here;
`AdapterSampleSplitSize` bounds the leaves of an accepted split from below. No minimum and no
upper machine; `AdapterSampleGap` gives an explicit family with separated-set bound 2 whose
minimum is exponential in the depth. No plant-level instance: `Completes` states the labels as
outputs, and no theorem here derives them from exactness (`confined_of_marked`,
`confined_of_open`). No merge closure. No Rust certificate and no correspondence with the
driver's checker. `Completes` and `sampleSep` read labels only at words of length at most `L`.
-/

namespace Minerva.Transition.Adapter.Sample

open Separation

/-- The words of length `n` over `{0, 1}`, in binary order. -/
def words (n : ℕ) : List (List Bool) :=
  (List.range (2 ^ n)).map fun j => (List.range n).map fun i => (j >>> (n - 1 - i)) % 2 == 1

/-- Both labels are defined and different. -/
def differ : Option Bool → Option Bool → Bool
  | some a, some b => a != b
  | _, _ => false

/-- A sample at the profile level: a label or `none` for each word. -/
abbrev ProfileSample := List Bool → Option Bool

/-- `T` completes `f` at depth `L` from view `i`: after each word of length at most `L` that
`f` labels, the output of `T` is the label. -/
def Completes {Mem I : Type} (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I) (L : ℕ)
    (f : ProfileSample) : Prop :=
  ∀ w : List Bool, w.length ≤ L → ∀ b, f w = some b → outAt T (T.init i) (w.map Sum.inl) = b

/-- Separation in a sample: a suffix `x` with `|x| ≤ L - max |u| |v|` and defined, different
labels at `u ++ x` and `v ++ x`. -/
def sampleSep (L : ℕ) (f : ProfileSample) (u v : List Bool) : Bool :=
  (List.range (L + 1)).any fun n => n + max u.length v.length ≤ L &&
    (words n).any fun x => differ (f (u ++ x)) (f (v ++ x))

/-- Each earlier word of the list is separated from each later one. -/
def pairwiseSep (L : ℕ) (f : ProfileSample) : List (List Bool) → Bool
  | [] => true
  | u :: ws => ws.all (fun v => sampleSep L f u v) && pairwiseSep L f ws

/-- A case split on the machine's output at a word; a leaf lists words. -/
inductive SampleSplit
  | leaf (ws : List (List Bool))
  | node (w : List Bool) (zero one : SampleSplit)

/-- The sample `f` with `w` labelled `b`. -/
def update (f : ProfileSample) (w : List Bool) (b : Bool) : ProfileSample :=
  fun x => if x = w then some b else f x

/-- The checker: every leaf holds at least `k` words of length at most `L`, pairwise
separated under the labels of its branch. -/
def SampleSplit.check (L k : ℕ) : SampleSplit → ProfileSample → Bool
  | .leaf ws, f => decide (k ≤ ws.length) && ws.all (·.length ≤ L) && pairwiseSep L f ws
  | .node w z o, f => z.check L k (update f w false) && o.check L k (update f w true)

private theorem length_of_mem_words {n : ℕ} {x : List Bool} (hx : x ∈ words n) :
    x.length = n := by
  simp only [words, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  simp

private theorem differ_eq_true {a b : Option Bool} (h : differ a b = true) :
    ∃ x y, a = some x ∧ b = some y ∧ x ≠ y := by
  cases a <;> cases b <;> simp_all [differ]

private theorem pairwise_of_pairwiseSep {L : ℕ} {f : ProfileSample} :
    ∀ {ws : List (List Bool)}, pairwiseSep L f ws = true →
      ws.Pairwise fun u v => sampleSep L f u v = true
  | [], _ => .nil
  | _ :: _, h => by
    simp only [pairwiseSep, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (pairwise_of_pairwiseSep h.2)

private theorem completes_update {Mem I : Type} {T : Transducer Mem I Bool Unit Unit Bool Empty}
    {i : I} {L : ℕ} {f : ProfileSample} {w : List Bool} {b : Bool} (hT : Completes T i L f)
    (hb : outAt T (T.init i) (w.map Sum.inl) = b) : Completes T i L (update f w b) := by
  intro x hx c hc
  by_cases hxw : x = w
  · subst hxw
    simp only [update, ↓reduceIte, Option.some.injEq] at hc
    exact hb.trans hc
  · simp only [update, if_neg hxw] at hc
    exact hT x hx c hc

/-- Pairwise separated words of a completed sample are separated by `T`: the separating
suffix of a pair stays within depth `L`, so `T` gives the two different labels after it. -/
theorem separates_of_sample {Mem I : Type} (T : Transducer Mem I Bool Unit Unit Bool Empty)
    (i : I) (L : ℕ) (f : ProfileSample) (n : ℕ) (p : Fin n → List Bool)
    (hT : Completes T i L f) (hs : ∀ k l, k < l → sampleSep L f (p k) (p l) = true) :
    T.Separates (T.init i) (fun k => (p k).map Sum.inl) := by
  refine Transducer.separates_of_lt fun k l hkl => ?_
  have h := hs k l hkl
  simp only [sampleSep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, -, hm, x, hx, hd⟩ := h
  obtain ⟨a, b, ha, hb, hab⟩ := differ_eq_true hd
  have hxm := length_of_mem_words hx
  have hk : (p k ++ x).length ≤ L := by
    have := le_max_left (p k).length (p l).length
    rw [List.length_append]
    omega
  have hl : (p l ++ x).length ≤ L := by
    have := le_max_right (p k).length (p l).length
    rw [List.length_append]
    omega
  have h1 := hT _ hk a ha
  have h2 := hT _ hl b hb
  rw [List.map_append] at h1 h2
  exact ⟨x.map Sum.inl, (), (), fun he => hab (h1.symm.trans (he.trans h2))⟩

/-- An accepted split bounds every completing machine: `k ≤ Fintype.card Mem`. -/
theorem check_sound {Mem I : Type} [Fintype Mem] (T : Transducer Mem I Bool Unit Unit Bool Empty)
    (i : I) (L k : ℕ) (f : ProfileSample) (t : SampleSplit) (h : t.check L k f = true)
    (hT : Completes T i L f) : k ≤ Fintype.card Mem := by
  induction t generalizing f with
  | leaf ws =>
    simp only [SampleSplit.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hk, -⟩, hpw⟩ := h
    have hs := separates_of_sample T i L f ws.length (fun k => ws[k]) hT fun k l hkl =>
      List.pairwise_iff_getElem.mp (pairwise_of_pairwiseSep hpw) k l k.2 l.2 hkl
    have hc := hs.card_le
    rw [Fintype.card_fin] at hc
    omega
  | node w z o ihz iho =>
    simp only [SampleSplit.check, Bool.and_eq_true] at h
    cases hb : outAt T (T.init i) (w.map Sum.inl)
    · exact ihz _ h.1 (completes_update hT hb)
    · exact iho _ h.2 (completes_update hT hb)

end Minerva.Transition.Adapter.Sample

/-- info: 'Minerva.Transition.Adapter.Sample.words' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.words

/-- info: 'Minerva.Transition.Adapter.Sample.differ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.differ

/-- info: 'Minerva.Transition.Adapter.Sample.ProfileSample' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.ProfileSample

/-- info: 'Minerva.Transition.Adapter.Sample.Completes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Completes

/-- info: 'Minerva.Transition.Adapter.Sample.sampleSep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.sampleSep

/-- info: 'Minerva.Transition.Adapter.Sample.pairwiseSep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.pairwiseSep

/-- info: 'Minerva.Transition.Adapter.Sample.SampleSplit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.SampleSplit

/-- info: 'Minerva.Transition.Adapter.Sample.update' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.update

/-- info: 'Minerva.Transition.Adapter.Sample.SampleSplit.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.SampleSplit.check

/-- info: 'Minerva.Transition.Adapter.Sample.separates_of_sample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.separates_of_sample

/-- info: 'Minerva.Transition.Adapter.Sample.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.check_sound
