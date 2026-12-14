import Minerva.Transition.AdapterSampleCoding

set_option autoImplicit false

/-!
# The size of case splits

## The question

`SampleSplit.check` accepts a split whose leaves hold `k` pairwise separated words under the
labels of their branches. How many leaves must an accepted split have when the separated sets of
the sample have at most `w` words?

## What the module owns

* `SampleSplit.leaves`: the number of leaves of a split.
* `sepBound_update`, `check_leaves`.

## The answer

At least `2 ^ ⌈(k - w) / (L + 1)⌉` (`check_leaves`). Relabelling `q` changes separation only for
pairs with a prefix of `q` among them, since the label read is at `u ++ x`, and `q` has at most
`L + 1` prefixes of length at most `L`; so one more label adds at most `L + 1` words to a
separated set (`sepBound_update`). By induction on the split, each node adds `L + 1` to the bound
and doubles the leaves.

## Credit

The prefix-counting bound: a literature report (17 November 2026), restated for this checker.

## Not claimed

* No certificate format beyond splits is implemented.
-/

namespace Minerva.Transition.Adapter.Sample

/-- The number of leaves of a split. -/
def SampleSplit.leaves : SampleSplit → ℕ
  | .leaf _ => 1
  | .node _ z o => z.leaves + o.leaves

/-- `pairwiseSep` is `List.Pairwise`. -/
private theorem pairwiseSep_iff {L : ℕ} {f : ProfileSample} :
    ∀ {ws : List (List Bool)}, pairwiseSep L f ws = true ↔
      ws.Pairwise fun u v => sampleSep L f u v = true
  | [] => by simp [pairwiseSep]
  | u :: ws => by
    simp only [pairwiseSep, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons]
    rw [pairwiseSep_iff]

private theorem differ_self (a : Option Bool) : differ a a = false := by
  cases a <;> simp [differ]

/-- A word is not separated from itself. -/
private theorem sampleSep_self (L : ℕ) (f : ProfileSample) (u : List Bool) :
    sampleSep L f u u = false := by
  simp [sampleSep, differ_self]

/-- A pairwise separated list has no duplicates. -/
private theorem nodup_of_pairwise {L : ℕ} {f : ProfileSample} {ws : List (List Bool)}
    (h : ws.Pairwise fun u v => sampleSep L f u v = true) : ws.Nodup :=
  h.imp fun {u v} huv he => by
    subst he
    rw [sampleSep_self] at huv
    exact Bool.false_ne_true huv

/-- Labels after a word that is not a prefix of `q` do not see the relabelling of `q`. -/
private theorem update_append {f : ProfileSample} {q : List Bool} {b : Bool} {u : List Bool}
    (hu : ¬ u <+: q) (x : List Bool) : update f q b (u ++ x) = f (u ++ x) := by
  simp only [update]
  rw [if_neg]
  rintro he
  exact hu ⟨x, he⟩

private theorem sampleSep_update {L : ℕ} {f : ProfileSample} {q : List Bool} {b : Bool}
    {u v : List Bool} (hu : ¬ u <+: q) (hv : ¬ v <+: q) :
    sampleSep L (update f q b) u v = sampleSep L f u v := by
  simp only [sampleSep, update_append hu, update_append hv]

theorem sepBound_update (L : ℕ) (f : ProfileSample) (c : ℕ) (h : SepBound L f c)
    (q : List Bool) (b : Bool) : SepBound L (update f q b) (c + (L + 1)) := by
  intro ws hlen hsep
  have hpw := pairwiseSep_iff.mp hsep
  simp only [List.all_eq_true, decide_eq_true_eq] at hlen
  have hsplit := List.length_eq_length_filter_add (l := ws) fun u => u.isPrefixOf q
  have hR : (ws.filter fun u => !u.isPrefixOf q).length ≤ c := by
    apply h
    · simp only [List.all_eq_true, decide_eq_true_eq]
      exact fun x hx => hlen x (List.mem_of_mem_filter hx)
    · apply pairwiseSep_iff.mpr
      refine List.Pairwise.imp_of_mem ?_ (hpw.sublist List.filter_sublist)
      intro u v hu hv huv
      simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hu hv
      have hu' : ¬ u <+: q := by rw [← List.isPrefixOf_iff_prefix, hu.2]; simp
      have hv' : ¬ v <+: q := by rw [← List.isPrefixOf_iff_prefix, hv.2]; simp
      rwa [sampleSep_update hu' hv'] at huv
  have hP : (ws.filter fun u => u.isPrefixOf q).length ≤ L + 1 := by
    set P := ws.filter fun u => u.isPrefixOf q with hPdef
    have hmem : ∀ x ∈ P, x <+: q ∧ x.length ≤ L := fun x hx => by
      rw [hPdef, List.mem_filter, List.isPrefixOf_iff_prefix] at hx
      exact ⟨hx.2, hlen x hx.1⟩
    have hnd : P.Nodup := (nodup_of_pairwise hpw).sublist List.filter_sublist
    have hnd' : (P.map List.length).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
      exact (List.prefix_of_prefix_length_le (hmem x hx).1 (hmem y hy).1 hxy.le).eq_of_length hxy
    have hsub : P.map List.length ⊆ List.range (L + 1) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
      exact List.mem_range.mpr (Nat.lt_succ_of_le (hmem x hx).2)
    have := (hnd'.subperm hsub).length_le
    simpa using this
  omega

theorem check_leaves (L k w : ℕ) (t : SampleSplit) (f : ProfileSample)
    (hw : SepBound L f w) (h : t.check L k f = true) :
    2 ^ ((k - w + L) / (L + 1)) ≤ t.leaves := by
  induction t generalizing f w with
  | leaf ws =>
    simp only [SampleSplit.check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hl⟩, hp⟩ := h
    have := hw ws hl hp
    have h0 : (k - w + L) / (L + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0, SampleSplit.leaves]
  | node q z o ihz iho =>
    simp only [SampleSplit.check, Bool.and_eq_true] at h
    have hz := ihz (w + (L + 1)) (update f q false) (sepBound_update L f w hw q false) h.1
    have ho := iho (w + (L + 1)) (update f q true) (sepBound_update L f w hw q true) h.2
    have hdiv : (k - w + L) / (L + 1) ≤ (k - (w + (L + 1)) + L) / (L + 1) + 1 := by
      rw [← Nat.add_div_right _ (Nat.succ_pos L)]
      exact Nat.div_le_div_right (by omega)
    calc 2 ^ ((k - w + L) / (L + 1))
        ≤ 2 ^ ((k - (w + (L + 1)) + L) / (L + 1) + 1) := Nat.pow_le_pow_right (by norm_num) hdiv
      _ = 2 ^ ((k - (w + (L + 1)) + L) / (L + 1)) + 2 ^ ((k - (w + (L + 1)) + L) / (L + 1)) := by
          ring
      _ ≤ z.leaves + o.leaves := Nat.add_le_add hz ho
      _ = (SampleSplit.node q z o).leaves := rfl


end Minerva.Transition.Adapter.Sample

/-- info: 'Minerva.Transition.Adapter.Sample.sepBound_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.sepBound_update

/-- info: 'Minerva.Transition.Adapter.Sample.check_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.check_leaves
