import Minerva.Experiments.FutureEvidence.TwoCounterWidthBound

/-!
# Width-two backward bases by chart admission

The synthesis and admission contract (report lines 385-430) and (report
lines 453-489). The source is normalized by the computed minima of `TwoCounterScalar`
(`normal S`). Its own path bound `H' S = H (normal S)` limits every axis threshold
(`minWin_le_H`), and so does raw `H S` (`minWin_normal_le_H`). Under W2 the linear
ceiling `T + (2 n - 1) M` of `TwoCounterWidthBound`, from the coefficients of `S`, also
limits them (`minWin_normal_le_width`). The producer searches below this ceiling (
G2); before, it searched below `H' S`. The admission statements did not change. At a
coreachable control, `axisP S v` is the least `x ≤ T + (2 n - 1) M` with an activated
hit at `(x, 0)`, found by `search`; `axisQ S v` is the same at `(0, y)`. Under the
all-control W2 promise every probe is exact (`hit_iff`), the predicate is monotone, and
`axisP_spec`, `axisQ_spec` give the least axis points of the normalized winning set.

`candidate S` lists no point at a control that no seed is reachable from, the minima
alone when `axisP S v = 0`, and else `minima + (0, Q)` and `minima + (P, 0)` in the
order of `Canonical`. `admit` builds the table (`candidateTable`) once and gives the
same lookup to both checks and to the result. Under W2 it is
the exact canonical basis (`synthesis_exact`, `synthesis_canonical`). `admit S`
returns it only when the chart checker of `TwoCounterChart` accepts it and it is
canonical. `admit_iff` proves that `admit S` returns a basis exactly when every
control is W2, and `admit_sound` proves that a returned basis is exact and
canonical. Outside W2 the producer returns `none`.

Every loop has a proved clock. The minima table of `TwoCounterScalar` is computed
once. Then each control makes one coreachability probe (`coreachableB`) and, when it
is coreachable, two searches of at most `Nat.log2 (T + (2 n - 1) M) + 1` probes each. Each probe
is one `activatedHit`, with `m + 1` passes of `n` rounds. The chart check
(`exactCandidate`) makes one activated closure per chart origin, with at most `2 n`
origins. No loop is bounded by the ceiling or by another magnitude. Under `T = M` and
`R = n M` the ceiling is `2 R`, which fits u64 up to `R = 2 ^ 63 - 1`.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterSynthesis

open TwoCounterBackwardBasis TwoCounterActivation TwoCounterScalar TwoCounterChart
  TwoCounterPathBound TwoCounterWidthBound

variable (S : Source)

/-! ## The normalized source and its bound -/

/-- The source normalized by the computed minima. -/
def normal : Source := normalize S (minima S)

/-- The path bound of the normalized source, from its own coefficients. The producer
no longer searches below it; the examples compare it with the linear ceiling. -/
def H' : Nat := H (normal S)

/-- The first axis threshold: the least `x ≤ T + (2 n - 1) M` with a hit at `(x, 0)`.
The ceiling is `2 R` under `T = M` and `R = n M`, and it fits u64 up to
`R = 2 ^ 63 - 1`. -/
def axisP (v : Fin S.n) : Nat :=
  search (fun x => activatedHit (normal S) v (x, 0)) (maxSeed S + (2 * S.n - 1) * maxStep S)

/-- The second axis threshold: the least `y ≤ T + (2 n - 1) M` with a hit at `(0, y)`. -/
def axisQ (v : Fin S.n) : Nat :=
  search (fun y => activatedHit (normal S) v (0, y)) (maxSeed S + (2 * S.n - 1) * maxStep S)

/-! ## The candidate -/

/-- The candidate basis at every control, stored as a list. The minima table, the
normalized source and the ceiling are computed once. -/
def candidateTable : List (List (Nat × Nat)) :=
  let t := minimaTable S
  let N := normalize S (lookup t)
  let h := maxSeed S + (2 * S.n - 1) * maxStep S
  List.ofFn fun v : Fin S.n =>
    if coreachableB S v then
      let p := search (fun x => activatedHit N v (x, 0)) h
      let q := search (fun y => activatedHit N v (0, y)) h
      if p = 0 then [lookup t v] else [lookup t v + (0, q), lookup t v + (p, 0)]
    else []

/-- The candidate basis, read from the table. Each call builds the table; `admit` binds
it once and reads every control from that one table. -/
def candidate (v : Fin S.n) : List (Nat × Nat) := (candidateTable S).getD v.val []

variable {S}

theorem candidate_eq (v : Fin S.n) :
    candidate S v =
      if coreachableB S v then
        if axisP S v = 0 then [minima S v]
        else [minima S v + (0, axisQ S v), minima S v + (axisP S v, 0)]
      else [] := by
  simp [candidate, candidateTable, axisP, axisQ, normal, minima]
  rfl

theorem candidate_length (v : Fin S.n) : (candidate S v).length ≤ 2 := by
  rw [candidate_eq]
  split_ifs <;> simp

/-! ## Exact probes under W2 -/

/-- Under the W2 promise every activated probe of the normalized source is exact. -/
theorem hit_iff (w2 : ∀ v, W2At S v) (v : Fin S.n) (z : Nat × Nat) :
    activatedHit (normal S) v z = true ↔ Win (normal S) v z :=
  (win_iff_activatedHit (isMinima_minima S) (fun u _ => w2 u) z).symm.trans
    (win_normalize_iff (fun u x h => (isMinima_minima S u).1 x h) v z).symm

/-- Under W2, at a coreachable control the normalized winning set is
`{z | P ≤ z.1 ∨ Q ≤ z.2}`, with both thresholds zero or both positive. -/
theorem axis_shape (w2 : ∀ v, W2At S v) {v : Fin S.n} (c : Coreachable S v) :
    ∃ P Q, (∀ z, Win (normal S) v z ↔ P ≤ z.1 ∨ Q ≤ z.2) ∧ (P = 0 ↔ Q = 0) := by
  obtain ⟨P, Q, hb⟩ := (maxClosed_iff_box_normalize (isMinima_minima S) c).1
    ((w2At_iff_maxClosed_normalize (isMinima_minima S) c).1 (w2 v))
  have win : ∀ z, Win (normal S) v z ↔ P ≤ z.1 ∨ Q ≤ z.2 := fun z => by
    have h := Set.ext_iff.1 hb z
    change ¬ Win (normal S) v z ↔ z.1 < P ∧ z.2 < Q at h
    by_cases w : Win (normal S) v z
    · refine ⟨fun _ => ?_, fun _ => w⟩
      by_contra hc
      exact h.2 (by omega) w
    · exact ⟨fun h' => absurd h' w, fun h' => absurd (h.1 w) (by omega)⟩
  by_cases zero : P = 0 ∨ Q = 0
  · refine ⟨0, 0, fun z => ⟨fun _ => Or.inl (Nat.zero_le _), fun _ => ?_⟩, Iff.rfl⟩
    exact (win z).2 (by omega)
  · exact ⟨P, Q, win, by omega⟩

/-- A minimal winning marking `z` of `normal S` gives the minimal winning marking
`minima S v + z` of `S`. -/
private theorem minWin_of_minWin_normal {v : Fin S.n} {z : Nat × Nat}
    (h : MinWin (normal S) v z) : MinWin S v (minima S v + z) := by
  have hl : ∀ u x, Win S u x → minima S u ≤ x := fun u x w => (isMinima_minima S u).1 x w
  refine ⟨(win_normalize_iff hl v z).1 h.1, fun y w le => ?_⟩
  have lo := hl v y w
  have eq : minima S v + (y - minima S v) = y := by
    simp only [Prod.le_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub] at lo ⊢
    omega
  have wy : Win (normal S) v (y - minima S v) :=
    (win_normalize_iff hl v _).2 (by rw [eq]; exact w)
  have below : y - minima S v ≤ z := by
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      at le lo ⊢
    omega
  rw [← h.2 _ wy below, eq]

/-- The raw bound also limits the normalized source. The producer searches below
`maxSeed S + (2 * S.n - 1) * maxStep S` (`minWin_normal_le_width`). Every minimal
winning marking `z` of `normal S` gives the minimal winning marking `minima S v + z` of
`S`, so raw `H S` also bounds `z`. A port may thus search below raw `H S`. No width
promise is used. -/
theorem minWin_normal_le_H {v : Fin S.n} {z : Nat × Nat} (h : MinWin (normal S) v z) :
    z ≤ (H S, H S) := by
  have bound := minWin_le_H (minWin_of_minWin_normal h)
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at bound ⊢
  omega

/-- Under W2 the linear ceiling also limits the normalized source: every minimal winning
marking of `normal S` is at most `T + (2 n - 1) M`, from the coefficients of `S`. -/
theorem minWin_normal_le_width (w2 : ∀ v, W2At S v) {v : Fin S.n} {z : Nat × Nat}
    (h : MinWin (normal S) v z) :
    z ≤ (maxSeed S + (2 * S.n - 1) * maxStep S, maxSeed S + (2 * S.n - 1) * maxStep S) := by
  have bound := minWin_le_width w2 (minWin_of_minWin_normal h)
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at bound ⊢
  omega

private theorem fst_le_width (w2 : ∀ v, W2At S v) {v : Fin S.n} {P Q : Nat}
    (shape : ∀ z, Win (normal S) v z ↔ P ≤ z.1 ∨ Q ≤ z.2) (zero : P = 0 ↔ Q = 0) :
    P ≤ maxSeed S + (2 * S.n - 1) * maxStep S := by
  rcases Nat.eq_zero_or_pos P with p | p
  · omega
  have mw : MinWin (normal S) v (P, 0) := ⟨(shape _).2 (Or.inl le_rfl), fun y w le => by
    have := (shape y).1 w
    simp only [Prod.le_def] at le
    ext <;> simp only <;> omega⟩
  exact (minWin_normal_le_width w2 mw).1

private theorem snd_le_width (w2 : ∀ v, W2At S v) {v : Fin S.n} {P Q : Nat}
    (shape : ∀ z, Win (normal S) v z ↔ P ≤ z.1 ∨ Q ≤ z.2) (zero : P = 0 ↔ Q = 0) :
    Q ≤ maxSeed S + (2 * S.n - 1) * maxStep S := by
  rcases Nat.eq_zero_or_pos Q with q | q
  · omega
  have mw : MinWin (normal S) v (0, Q) := ⟨(shape _).2 (Or.inr le_rfl), fun y w le => by
    have := (shape y).1 w
    simp only [Prod.le_def] at le
    ext <;> simp only <;> omega⟩
  exact (minWin_normal_le_width w2 mw).2

/-- Under W2, `axisP S v` is the least first coordinate of a winning normalized marking
on the first axis. The search ceiling comes from `minWin_normal_le_width`. -/
theorem axisP_spec (w2 : ∀ v, W2At S v) {v : Fin S.n} (c : Coreachable S v) :
    Win (normal S) v (axisP S v, 0) ∧ ∀ x, Win (normal S) v (x, 0) → axisP S v ≤ x := by
  obtain ⟨P, Q, shape, zero⟩ := axis_shape w2 c
  have top : activatedHit (normal S) v (maxSeed S + (2 * S.n - 1) * maxStep S, 0) = true :=
    (hit_iff w2 v _).2 ((shape _).2 (Or.inl (fst_le_width w2 shape zero)))
  have spec := search_spec (p := fun x => activatedHit (normal S) v (x, 0))
    (fun z z' h le => (hit_iff w2 v _).2 (win_mono _ ((hit_iff w2 v _).1 h) ⟨le, le_rfl⟩)) top
  exact ⟨(hit_iff w2 v _).1 spec.1, fun x w => spec.2 x ((hit_iff w2 v _).2 w)⟩

/-- Under W2, `axisQ S v` is the least second coordinate of a winning normalized
marking on the second axis. -/
theorem axisQ_spec (w2 : ∀ v, W2At S v) {v : Fin S.n} (c : Coreachable S v) :
    Win (normal S) v (0, axisQ S v) ∧ ∀ y, Win (normal S) v (0, y) → axisQ S v ≤ y := by
  obtain ⟨P, Q, shape, zero⟩ := axis_shape w2 c
  have top : activatedHit (normal S) v (0, maxSeed S + (2 * S.n - 1) * maxStep S) = true :=
    (hit_iff w2 v _).2 ((shape _).2 (Or.inr (snd_le_width w2 shape zero)))
  have spec := search_spec (p := fun y => activatedHit (normal S) v (0, y))
    (fun z z' h le => (hit_iff w2 v _).2 (win_mono _ ((hit_iff w2 v _).1 h) ⟨le_rfl, le⟩)) top
  exact ⟨(hit_iff w2 v _).1 spec.1, fun y w => spec.2 y ((hit_iff w2 v _).2 w)⟩

private theorem axis_eq (w2 : ∀ v, W2At S v) {v : Fin S.n} (c : Coreachable S v) {P Q : Nat}
    (shape : ∀ z, Win (normal S) v z ↔ P ≤ z.1 ∨ Q ≤ z.2) (zero : P = 0 ↔ Q = 0) :
    axisP S v = P ∧ axisQ S v = Q := by
  obtain ⟨wp, lp⟩ := axisP_spec w2 c
  obtain ⟨wq, lq⟩ := axisQ_spec w2 c
  have p1 := lp P ((shape _).2 (Or.inl le_rfl))
  have q1 := lq Q ((shape _).2 (Or.inr le_rfl))
  have p2 := (shape _).1 wp
  have q2 := (shape _).1 wq
  simp only at p2 q2
  omega

/-! ## Synthesis under W2 -/

/-- Under W2 the candidate is the exact basis at every control. -/
theorem synthesis_exact (w2 : ∀ v, W2At S v) (v : Fin S.n) :
    WinSet S v = Up S (candidate S) v := by
  ext x
  change Win S v x ↔ ∃ c ∈ candidate S v, c ≤ x
  rw [candidate_eq]
  by_cases c : Coreachable S v
  · rw [if_pos (coreachableB_iff.2 c)]
    obtain ⟨P, Q, shape, zero⟩ := axis_shape w2 c
    obtain ⟨hP, hQ⟩ := axis_eq w2 c shape zero
    rw [hP, hQ]
    have key : Win S v x ↔ minima S v ≤ x ∧
        (P ≤ x.1 - (minima S v).1 ∨ Q ≤ x.2 - (minima S v).2) := by
      have eq : ∀ l : Nat × Nat, l ≤ x → l + (x - l) = x := fun l le => by
        simp only [Prod.le_def, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub] at le ⊢
        omega
      constructor
      · intro w
        have le := (isMinima_minima S v).1 x w
        refine ⟨le, (shape (x - minima S v)).1 ((win_normalize_iff (fun u y h => (isMinima_minima S u).1 y h)
          v _).2 ?_)⟩
        rwa [eq _ le]
      · rintro ⟨le, h⟩
        have w := (win_normalize_iff (fun u y h => (isMinima_minima S u).1 y h) v _).1
          ((shape (x - minima S v)).2 h)
        rwa [eq _ le] at w
    rw [key]
    split_ifs with p0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
      constructor
      · exact fun h => h.1
      · intro le
        refine ⟨le, Or.inl ?_⟩
        omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        Prod.le_def, Prod.fst_add, Prod.snd_add]
      omega
  · rw [if_neg (fun h => c (coreachableB_iff.1 h))]
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    exact fun w => c ⟨x, w⟩

/-- Under W2 the candidate is canonical. -/
theorem synthesis_canonical (w2 : ∀ v, W2At S v) : Canonical S (candidate S) := by
  intro v
  rw [candidate_eq]
  by_cases c : Coreachable S v
  · rw [if_pos (coreachableB_iff.2 c)]
    obtain ⟨P, Q, shape, zero⟩ := axis_shape w2 c
    obtain ⟨hP, hQ⟩ := axis_eq w2 c shape zero
    split_ifs with p0
    · exact List.pairwise_singleton _ _
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        Prod.fst_add, Prod.snd_add, List.not_mem_nil, List.Pairwise.nil, and_true,
        IsEmpty.forall_iff, implies_true]
      omega
  · rw [if_neg (fun h => c (coreachableB_iff.1 h))]
    exact List.Pairwise.nil

/-! ## Combined admission -/

variable (S) in
/-- Return the candidate only when the chart checker accepts it and it is canonical. The
candidate table is built once; both checks and the result read the same table. -/
def admit : Option (Fin S.n → List (Nat × Nat)) :=
  let t := candidateTable S
  let C : Fin S.n → List (Nat × Nat) := fun v => t.getD v.val []
  if exactCandidate S C && canonicalB S C then some C else none

/-- `admit` in terms of `candidate`. -/
theorem admit_def :
    admit S =
      if exactCandidate S (candidate S) && canonicalB S (candidate S) then some (candidate S)
      else none :=
  rfl

/-- An exact family of at most two points at every control is W2 at every control. -/
theorem w2At_of_exact {C : Fin S.n → List (Nat × Nat)} (h : ∀ v, WinSet S v = Up S C v)
    (len : ∀ v, (C v).length ≤ 2) (v : Fin S.n) : W2At S v := by
  have up : ∀ x, x ∈ WinSet S v ↔ ∃ c ∈ C v, c ≤ x := fun x => by rw [h v]; rfl
  have l := len v
  rcases hC : C v with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · refine Or.inl (Set.ext fun x => ?_)
    simp [up, hC]
  · refine Or.inr (Or.inl ⟨a, Set.ext fun x => ?_⟩)
    simp [up, hC]
  · refine Or.inr (Or.inr ⟨a, b, Set.ext fun x => ?_⟩)
    simp [up, hC]
  · rw [hC] at l
    simp at l

/-- Under W2 the producer returns the candidate. -/
theorem admit_eq (w2 : ∀ v, W2At S v) : admit S = some (candidate S) := by
  rw [admit_def]
  rw [if_pos]
  simp only [Bool.and_eq_true]
  exact ⟨exactCandidate_iff.2 (synthesis_exact w2), canonicalB_iff.2 (synthesis_canonical w2)⟩

/-- Combined admission: the producer returns a basis exactly when every control is W2. -/
theorem admit_iff : (admit S).isSome ↔ ∀ v, W2At S v := by
  refine ⟨fun h => ?_, fun w2 => by rw [admit_eq w2]; rfl⟩
  rw [admit_def] at h
  split at h
  · rename_i acc
    simp only [Bool.and_eq_true] at acc
    exact w2At_of_exact (exactCandidate_iff.1 acc.1) candidate_length
  · cases h

theorem admit_eq_some_iff {C : Fin S.n → List (Nat × Nat)} :
    admit S = some C ↔ (∀ v, W2At S v) ∧ C = candidate S := by
  constructor
  · intro h
    have w2 := admit_iff.1 (by rw [h]; rfl)
    rw [admit_eq w2] at h
    exact ⟨w2, (Option.some.inj h).symm⟩
  · rintro ⟨w2, rfl⟩
    exact admit_eq w2

/-- A returned basis is exact and canonical, with no promise. -/
theorem admit_sound {C : Fin S.n → List (Nat × Nat)} (h : admit S = some C) :
    (∀ v, WinSet S v = Up S C v) ∧ Canonical S C := by
  rw [admit_def] at h
  split at h
  · rename_i acc
    cases h
    simp only [Bool.and_eq_true] at acc
    exact ⟨exactCandidate_iff.1 acc.1, canonicalB_iff.1 acc.2⟩
  · cases h

/-- Outside W2 the producer returns no basis. -/
theorem admit_eq_none_iff : admit S = none ↔ ¬ ∀ v, W2At S v := by
  rw [← admit_iff, Option.not_isSome_iff_eq_none]

end Minerva.Experiments.FutureEvidence.TwoCounterSynthesis

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.normal

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.H'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.H'

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisP' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisP

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisQ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisQ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidateTable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidateTable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate_eq

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.candidate_length

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.hit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.hit_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axis_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axis_shape

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.minWin_normal_le_H' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.minWin_normal_le_H

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.minWin_normal_le_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.minWin_normal_le_width

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisP_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisP_spec

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisQ_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.axisQ_spec

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.synthesis_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.synthesis_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.synthesis_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.synthesis_canonical

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_def' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_def

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.w2At_of_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.w2At_of_exact

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq_some_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_sound

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterSynthesis.admit_eq_none_iff
