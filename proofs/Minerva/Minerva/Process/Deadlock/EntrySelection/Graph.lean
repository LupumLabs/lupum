import Minerva.Process.Deadlock.EntrySelection.Machine

/-!
# Entry selection: tokens

One pass over a sorted edge list computes reachability: the token set after `j` edges is the set
of nodes reachable from node `0` by the first `j` edges.

## What the module owns

* `getElem_eq_UV`, `sorted_lt`: edge `k` is `(U k, V k)`, with `U k < V k < n`.
* `tok_zero`, `tok_succ`, `tok_mono`, `tok_lt`, `tok_iff_reaches`: the tokens before any edge,
  after one more edge, monotone in the edges, below `n`, and after all edges.

## Proof

An edge among the first `j` starts at or before the source of edge `j`, hence below its target,
so a path that reaches `V j` by edge `j` cannot leave it by an earlier edge (`tok_succ`).
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- An index in range reads the entry of the list. -/
private theorem getD_eq_getElem {k : ℕ} (hk : k < es.length) : es.getD k (0, 0) = es[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Edge `k` in range is the pair of its source and target. -/
theorem getElem_eq_UV {k : ℕ} (hk : k < es.length) : es[k] = (U es k, V es k) := by
  unfold U V
  rw [getD_eq_getElem es hk]

/-- Every edge goes up and stays below `n`. -/
theorem sorted_lt (hs : Sorted n es) {k : ℕ} (hk : k < es.length) :
    U es k < V es k ∧ V es k < n := by
  have h := hs.2 _ (List.getElem_mem hk)
  rw [getElem_eq_UV es hk] at h
  exact h

/-- With no edge only node `0` holds the token. -/
theorem tok_zero (w : ℕ) : Tok es 0 w ↔ w = 0 := by
  constructor
  · intro h
    unfold Tok at h
    rw [List.take_zero] at h
    induction h with
    | refl => rfl
    | tail _ he _ => simp at he
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- An edge among the first `j` starts no later than edge `j`. -/
private theorem fst_le_of_mem_take (hs : Sorted n es) {j : ℕ} (hj : j < es.length)
    {e : ℕ × ℕ} (he : e ∈ es.take j) : e.1 ≤ U es j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 he
  have h := List.pairwise_iff_getElem.1 hs.1 i j (by omega) hj (by omega)
  rw [getElem_eq_UV es hj] at h
  dsimp only at h
  omega

/-- Edge `j` moves the token from its source to its target and does nothing else. -/
theorem tok_succ (hs : Sorted n es) {j : ℕ} (hj : j < es.length) (w : ℕ) :
    Tok es (j + 1) w ↔ Tok es j w ∨ (Tok es j (U es j) ∧ w = V es j) := by
  have hlt := (sorted_lt n es hs hj).1
  have htake : es.take (j + 1) = es.take j ++ [(U es j, V es j)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, getElem_eq_UV es hj]
    rfl
  constructor
  · intro h
    unfold Tok at h
    rw [htake] at h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | tail _ he ih =>
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | he
      · rcases ih with ih | ⟨_, rfl⟩
        · exact Or.inl (ih.tail he)
        · have h := fst_le_of_mem_take n es hs hj he
          dsimp only at h
          omega
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rcases ih with ih | ⟨_, h⟩
        · exact Or.inr ⟨ih, rfl⟩
        · omega
  · rintro (h | ⟨h, rfl⟩)
    · unfold Tok at h ⊢
      exact h.mono fun u v huv => List.take_subset_take_left es (Nat.le_succ j) huv
    · unfold Tok at h ⊢
      rw [htake]
      exact (h.mono fun u v huv => List.mem_append_left _ huv).tail
        (List.mem_append_right _ (List.mem_singleton_self _))

/-- Tokens grow with the number of edges used. -/
theorem tok_mono {i j : ℕ} (h : i ≤ j) {w : ℕ} (hw : Tok es i w) : Tok es j w := by
  exact hw.mono fun _ _ huv => List.take_subset_take_left es h huv

/-- A token is a node. -/
theorem tok_lt (hn : 0 < n) (hs : Sorted n es) {j w : ℕ} (hw : Tok es j w) : w < n := by
  induction hw with
  | refl => exact hn
  | tail _ he _ => exact (hs.2 _ (List.mem_of_mem_take he)).2

/-- All edges: reachability of the last node. -/
theorem tok_iff_reaches : Tok es es.length (n - 1) ↔ Reaches n es := by
  unfold Tok Reaches
  rw [List.take_length]

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.getElem_eq_UV' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.getElem_eq_UV

/-- info: 'Minerva.Process.Deadlock.EntrySelection.sorted_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.sorted_lt

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_zero

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_succ

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_mono

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_lt

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_iff_reaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_iff_reaches
