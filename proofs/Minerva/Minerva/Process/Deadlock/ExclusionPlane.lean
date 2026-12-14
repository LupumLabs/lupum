import Minerva.Process.Deadlock.Exclusion

/-!
# The empty plane: three threads through the middle one

## The question

The knot (`ExclusionKnot`) shows that for three threads a blocked vector can have every pair
projection reachable without being reached. Suppose instead that threads `0` and `2` exclude
nothing, so that they meet only through thread `1`. Do the two restrictions through `1` then
decide reachability and deadlock of the maze?

Yes. A vector of the box is reached iff both projections are, and the maze reaches a dead end
iff one of the two restrictions does.

## What the module owns

* `cReach_iff_of_empty`: with the plane `{0, 2}` empty, a vector of the box is reached iff the
  restrictions to `{0, 1}` and to `{1, 2}` reach its projections.
* `deadEnd_iff_of_empty`: with the plane empty, the maze reaches a dead end iff one of the two
  restrictions does.

## Proof

Forward, `cReach_proj`. The converse is by induction on the position of thread `1`. At zero
every vector of the box is reached: a partner at zero excludes nothing, and `0` and `2` exclude
nothing. Let step `n` of thread `1` be against the side `a`, and let `b` be the other side.
Induct on a run of the restriction to `{a, 1}` that reaches the projection. If its last step is
of thread `1`, back `1` up one step and use the induction on `n`; the step sees the pair of
counters of the restricted run. If it is of thread `a`, back `a` up to its last step against
`1`; the later steps of `a` are against `b`, hence always enabled. Neither change moves the
projection to `{1, b}`.

At a reachable dead end an unfinished side waits against `1`, and thread `1` is unfinished,
since a finished `1` frees both sides. The projection to the side that `1` waits against is a
dead end of that restriction. The converse is `deadEnd_of_restrict`.

## Non-claims

The box hypothesis cannot be dropped: past the end of a word the projection no longer moves. The
module states nothing about more than three threads or about a maze whose three planes are all
nonempty, where the knot defeats the pairwise criterion. These are model theorems over the
coarse semantics of `Exclusion`. They make no claim about a Rust source program or the shipped
explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it.

## Citations

None published. Register items O151 and Q467, 15 November 2026: the case of an empty plane,
proved on paper in the RQ615a packet. Before this proof our audit explorer checked the first
statement on 5,490,808 vectors without a mismatch.
-/

namespace Minerva.Process.Deadlock.Exclusion

/-! ## Words and filters -/

section Lists

variable {α : Type*} {p : α → Bool}

/-- The filtered prefix of a word is a prefix of the filtered word. -/
private theorem filter_take_prefix (L : List α) (x : ℕ) :
    (L.take x).filter p = (L.filter p).take ((L.take x).filter p).length := by
  have h := congrArg (List.filter p) (List.take_append_drop x L)
  rw [List.filter_append] at h
  rw [← h]
  simp

/-- If the letter at `x`, if any, passes the filter, it is the next letter of the filtered
word. -/
private theorem getElem?_filter_take {L : List α} {x : ℕ}
    (hc : ∀ a, L[x]? = some a → p a = true) :
    (L.filter p)[((L.take x).filter p).length]? = L[x]? := by
  have h1 : (L.filter p).take ((L.take x).filter p).length ++
        (L.filter p).drop ((L.take x).filter p).length =
      (L.filter p).take ((L.take x).filter p).length ++ (L.drop x).filter p := by
    rw [List.take_append_drop, ← filter_take_prefix, ← List.filter_append, List.take_append_drop]
  have h2 : (L.filter p)[((L.take x).filter p).length]? = ((L.drop x).filter p)[0]? := by
    rw [← List.append_cancel_left h1, List.getElem?_drop, Nat.add_zero]
  have h3 : L[x]? = (L.drop x)[0]? := by rw [List.getElem?_drop, Nat.add_zero]
  rw [h2, h3]
  rw [h3] at hc
  cases hL : L.drop x with
  | nil => rfl
  | cons a t =>
    rw [hL] at hc
    simp [hc a rfl]

/-- One more letter adds one to the filtered prefix iff it passes the filter. -/
private theorem length_filter_take_succ {L : List α} {n : ℕ} {a : α} (h : L[n]? = some a) :
    ((L.take (n + 1)).filter p).length =
      ((L.take n).filter p).length + if p a then 1 else 0 := by
  rw [List.take_add_one, h]
  cases hp : p a <;> simp [List.filter_append, hp]

/-- The last passing letter before `x`: below it the filtered prefix is one shorter, and the
letters after it fail the filter. -/
private theorem exists_last_pass {L : List α} {x c : ℕ} (hx : x ≤ L.length)
    (h : ((L.take x).filter p).length = c + 1) :
    ∃ y < x, ((L.take y).filter p).length = c ∧ (∀ a, L[y]? = some a → p a = true) ∧
      ∀ z, y < z → z < x → ∃ a, L[z]? = some a ∧ p a = false := by
  induction x with
  | zero => simp at h
  | succ x ih =>
    obtain ⟨a, ha⟩ : ∃ a, L[x]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [length_filter_take_succ ha] at h
    cases hp : p a
    · rw [hp] at h
      obtain ⟨y, hy, h1, h2, h3⟩ := ih (by omega) (by simpa using h)
      refine ⟨y, by omega, h1, h2, fun z hz1 hz2 => ?_⟩
      by_cases hz : z = x
      · exact ⟨a, hz ▸ ha, hp⟩
      · exact h3 z hz1 (by omega)
    · rw [hp] at h
      refine ⟨x, by omega, by simpa using h, fun b hb => ?_, fun z hz1 hz2 => by omega⟩
      rw [ha] at hb
      cases hb
      exact hp

end Lists

/-! ## Projections -/

section Restrict

variable {Θ : Type*} [LinearOrder Θ] {M : Maze Θ} {S : Θ → Prop} [DecidablePred S]

/-- A thread of `S` keeps its steps against partners in `S`. -/
private theorem steps_restrict_in {i : Θ} (hi : S i) :
    (M.restrict S).steps i = (M.steps i).filter fun j => decide (S j) :=
  if_pos hi

/-- A thread outside `S` has the empty word. -/
private theorem steps_restrict_out {i : Θ} (hi : ¬S i) : (M.restrict S).steps i = [] :=
  if_neg hi

/-- A thread of `S` stands at the length of its filtered prefix. -/
private theorem proj_in {x : Θ → ℕ} {i : Θ} (hi : S i) :
    M.proj S x i = (((M.steps i).take (x i)).filter fun j => decide (S j)).length :=
  if_pos hi

/-- A thread outside `S` stands at zero. -/
private theorem proj_out {x : Θ → ℕ} {i : Θ} (hi : ¬S i) : M.proj S x i = 0 :=
  if_neg hi

/-- A coordinate of the projection reads only its own thread. -/
private theorem proj_update_ne {x : Θ → ℕ} {i m : Θ} {v : ℕ} (hm : m ≠ i) :
    M.proj S (Function.update x i v) m = M.proj S x m := by
  simp [Maze.proj, Function.update_of_ne hm]

/-- Against a partner in `S`, the projected counter is the counter of the maze. -/
private theorem val_proj {x : Θ → ℕ} {i j : Θ} (hi : S i) (hj : S j) :
    val (M.restrict S) i j (M.proj S x i) = val M i j (x i) := by
  rw [val, val, proj_in hi, steps_restrict_in hi, ← filter_take_prefix,
    List.count_filter (by simpa using hj)]

/-- If the next letter of a thread of `S`, if any, is in `S`, it is the next letter of the
projection. -/
private theorem getElem?_proj {x : Θ → ℕ} {i : Θ} (hi : S i)
    (hc : ∀ j, (M.steps i)[x i]? = some j → S j) :
    ((M.restrict S).steps i)[M.proj S x i]? = (M.steps i)[x i]? := by
  rw [proj_in hi, steps_restrict_in hi]
  exact getElem?_filter_take fun a ha => decide_eq_true (hc a ha)

/-- No thread steps against itself. -/
private theorem ne_of_letter {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) : i ≠ j :=
  fun h => M.irrefl i (by subst h; exact List.mem_of_getElem? hj)

/-- A partner at zero excludes nothing. -/
private theorem not_bad_at_zero (a j : Θ) (p : ℕ) : ¬M.bad a j p (val M j a 0) := by
  rw [show val M j a 0 = 0 by simp [val], M.symm]
  exact M.zero_free j a p

/-- A finished partner excludes nothing. -/
private theorem not_bad_at_end (a j : Θ) (p : ℕ) {n : ℕ} (hn : (M.steps j).length ≤ n) :
    ¬M.bad a j p (val M j a n) := by
  rw [val, List.take_of_length_le hn, M.symm]
  exact M.last_free j a p

/-- One thread runs on to `c`, each step enabled. -/
private theorem cReach_run {k : Θ → ℕ} {i : Θ} {c : ℕ} (hk : CReach M k) (hc : k i ≤ c)
    (h : ∀ z, k i ≤ z → z < c → CEnabled M (Function.update k i z) i) :
    CReach M (Function.update k i c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    refine (ih (by omega) fun z h1 h2 => h z h1 (by omega)).tail
      ⟨i, h _ (by omega) (by omega), ?_⟩
    rw [Function.update_self, Function.update_idem]
    rfl

/-- If every thread of `S` is disabled, with its next letter, if any, in `S`, and one is
unfinished, the projection is a dead end of the restriction. -/
private theorem deadEnd_proj {x : Θ → ℕ} (hu : ∃ i, S i ∧ x i < (M.steps i).length)
    (hn : ∀ i, S i → (∀ j, (M.steps i)[x i]? = some j → S j) ∧ ¬CEnabled M x i) :
    DeadEnd (M.restrict S) (M.proj S x) := by
  refine ⟨?_, fun i ⟨j, hj, hbad⟩ => ?_⟩
  · obtain ⟨i, hi, hlt⟩ := hu
    refine ⟨i, ?_⟩
    have h := getElem?_proj (x := x) hi (hn i hi).1
    rw [List.getElem?_eq_getElem hlt] at h
    exact (List.getElem?_eq_some_iff.mp h).1
  · by_cases hi : S i
    · rw [getElem?_proj hi (hn i hi).1] at hj
      have hSj := (hn i hi).1 j hj
      exact (hn i hi).2 ⟨j, hj, fun hb => hbad ⟨hi, hSj, by
        rw [val_proj hi hSj, val_proj hSj hi]
        exact hb⟩⟩
    · rw [steps_restrict_out hi] at hj
      simp at hj

end Restrict

/-! ## Three threads -/

section Three

variable {M : Maze (Fin 3)}

/-- The threads are the two sides and the middle. -/
private theorem fin3_cases {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) (i : Fin 3) :
    a = i ∨ i = 1 ∨ b = i := by
  revert a b i
  decide

/-- With thread `1` at zero, every vector of the box is reached. -/
private theorem cReach_of_mid_zero (h : ∀ p q, ¬M.bad 0 2 p q) {k : Fin 3 → ℕ} (hk1 : k 1 = 0)
    (hk : ∀ i, k i ≤ (M.steps i).length) : CReach M k := by
  have h0 : CReach M (Function.update (fun _ => 0) 0 (k 0)) :=
    cReach_run .refl (Nat.zero_le _) fun z _ hz => by
      obtain ⟨j, hj⟩ : ∃ j, (M.steps 0)[z]? = some j :=
        ⟨_, List.getElem?_eq_getElem (by have := hk 0; omega)⟩
      refine ⟨j, by rwa [Function.update_self], ?_⟩
      rw [Function.update_self, Function.update_of_ne (ne_of_letter hj).symm]
      exact not_bad_at_zero 0 j _
  have h2 := cReach_run (i := 2) (c := k 2) h0 (by simp) fun z _ hz => by
    obtain ⟨j, hj⟩ : ∃ j, (M.steps 2)[z]? = some j :=
      ⟨_, List.getElem?_eq_getElem (by have := hk 2; omega)⟩
    refine ⟨j, by rwa [Function.update_self], ?_⟩
    rw [Function.update_self, Function.update_of_ne (ne_of_letter hj).symm]
    by_cases hj0 : j = 0
    · subst hj0
      rw [M.symm]
      exact h _ _
    · rw [Function.update_of_ne hj0]
      exact not_bad_at_zero 2 j _
  convert h2 using 1
  funext m
  fin_cases m <;> simp [hk1]

/-- **The clock.** If step `n` of thread `1` is against the side `a`, the converse at position
`n` lifts to `n + 1`, by induction on a run of the restriction to `{a, 1}`. -/
private theorem cReach_step {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (hfree : ∀ p q, ¬M.bad a b p q) {n : ℕ} (hn : (M.steps 1)[n]? = some a)
    (ih : ∀ k : Fin 3 → ℕ, k 1 = n → (∀ i, k i ≤ (M.steps i).length) →
      CReach (M.restrict (· ≠ b)) (M.proj (· ≠ b) k) →
      CReach (M.restrict (· ≠ a)) (M.proj (· ≠ a) k) → CReach M k)
    {y : Fin 3 → ℕ} (hy : CReach (M.restrict (· ≠ b)) y) (k : Fin 3 → ℕ) (hk1 : k 1 = n + 1)
    (hk : ∀ i, k i ≤ (M.steps i).length) (hky : M.proj (· ≠ b) k = y)
    (hka : CReach (M.restrict (· ≠ a)) (M.proj (· ≠ a) k)) : CReach M k := by
  induction hy generalizing k with
  | refl =>
    have h1 := congrFun hky 1
    rw [proj_in (S := (· ≠ b)) hb.symm, hk1, length_filter_take_succ hn] at h1
    simp [hab] at h1
  | @tail u _ hu hstep ihu =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hstep
    rcases fin3_cases ha hb hab i with rfl | rfl | rfl
    · -- The last step is of thread `a`: back up to its last step against `1`.
      have hpa := congrFun hky a
      rw [Function.update_self, proj_in (S := (· ≠ b)) hab] at hpa
      obtain ⟨y, hy, hy1, hy2, hy3⟩ := exists_last_pass (hk a) hpa
      have hP : M.proj (· ≠ b) (Function.update k a y) = u := by
        funext m
        by_cases hm : m = a
        · rw [hm, proj_in (S := (· ≠ b)) hab, Function.update_self, hy1]
        · rw [proj_update_ne hm, hky, Function.update_of_ne hm]
      have hPa : M.proj (· ≠ a) (Function.update k a y) = M.proj (· ≠ a) k := by
        funext m
        by_cases hm : m = a
        · rw [hm, proj_out (S := (· ≠ a)) (not_not.mpr rfl),
            proj_out (S := (· ≠ a)) (not_not.mpr rfl)]
        · rw [proj_update_ne hm]
      have hc := ihu (Function.update k a y) (by rw [Function.update_of_ne ha.symm]; exact hk1)
        (fun m => by
          by_cases hm : m = a
          · rw [hm, Function.update_self]
            have := hk a
            omega
          · rw [Function.update_of_ne hm]
            exact hk m)
        hP (by rw [hPa]; exact hka)
      have hlet := getElem?_proj (S := (· ≠ b)) (x := Function.update k a y) hab fun e he => by
        rw [Function.update_self] at he
        exact of_decide_eq_true (hy2 e he)
      rw [hP, hj, Function.update_self] at hlet
      have hSj : j ≠ b := of_decide_eq_true (hy2 j hlet.symm)
      have h1 := hc.tail ⟨a, ⟨j, by rw [Function.update_self]; exact hlet.symm, fun hM =>
        hbad ⟨hab, hSj, by
          rw [← hP, val_proj (S := (· ≠ b)) hab hSj, val_proj (S := (· ≠ b)) hSj hab]
          exact hM⟩⟩, rfl⟩
      rw [Function.update_self, Function.update_idem] at h1
      have h2 := cReach_run (i := a) (c := k a) h1 (by rw [Function.update_self]; omega)
        fun z hz1 hz2 => by
          rw [Function.update_self] at hz1
          obtain ⟨e, he, hpe⟩ := hy3 z (by omega) hz2
          have heb : e = b := by simpa using hpe
          rw [heb] at he
          exact ⟨b, by rw [Function.update_self]; exact he, hfree _ _⟩
      rwa [Function.update_idem, Function.update_eq_self] at h2
    · -- The last step is of thread `1`: back up one step of `1` and apply the clock.
      have hP : M.proj (· ≠ b) (Function.update k 1 n) = u := by
        funext m
        by_cases hm : m = 1
        · rw [hm]
          have h1 := congrFun hky 1
          rw [Function.update_self, proj_in (S := (· ≠ b)) hb.symm, hk1,
            length_filter_take_succ hn] at h1
          rw [proj_in (S := (· ≠ b)) hb.symm, Function.update_self]
          rw [if_pos (decide_eq_true hab)] at h1
          omega
        · rw [proj_update_ne hm, hky, Function.update_of_ne hm]
      have hPa : M.proj (· ≠ a) (Function.update k 1 n) = M.proj (· ≠ a) k := by
        funext m
        by_cases hm : m = 1
        · rw [hm, proj_in (S := (· ≠ a)) ha.symm, proj_in (S := (· ≠ a)) ha.symm,
            Function.update_self, hk1, length_filter_take_succ hn]
          simp
        · rw [proj_update_ne hm]
      have hc := ih (Function.update k 1 n) (Function.update_self ..)
        (fun m => by
          by_cases hm : m = 1
          · rw [hm, Function.update_self]
            have := hk 1
            omega
          · rw [Function.update_of_ne hm]
            exact hk m)
        (by rw [hP]; exact hu) (by rw [hPa]; exact hka)
      have hlet := getElem?_proj (S := (· ≠ b)) (x := Function.update k 1 n) hb.symm
        fun e he => by
          rw [Function.update_self, hn] at he
          cases he
          exact hab
      rw [hP, hj, Function.update_self, hn] at hlet
      have hja : j = a := Option.some.inj hlet
      rw [hja] at hbad
      have h1 := hc.tail ⟨1, ⟨a, by rw [Function.update_self]; exact hn, fun hM =>
        hbad ⟨hb.symm, hab, by
          rw [← hP, val_proj (S := (· ≠ b)) hb.symm hab, val_proj (S := (· ≠ b)) hab hb.symm]
          exact hM⟩⟩, rfl⟩
      rwa [Function.update_self, Function.update_idem, ← hk1, Function.update_eq_self] at h1
    · -- Thread `b` has the empty word in the restriction.
      rw [steps_restrict_out (S := (· ≠ b)) (not_not.mpr rfl)] at hj
      simp at hj

/-- The converse of the first theorem at every position `n` of thread `1`. -/
private theorem cReach_of_proj (h : ∀ p q, ¬M.bad 0 2 p q) (n : ℕ) :
    ∀ k : Fin 3 → ℕ, k 1 = n → (∀ i, k i ≤ (M.steps i).length) →
      CReach (M.restrict (· ≠ 2)) (M.proj (· ≠ 2) k) →
      CReach (M.restrict (· ≠ 0)) (M.proj (· ≠ 0) k) → CReach M k := by
  induction n with
  | zero => exact fun k hk1 hk _ _ => cReach_of_mid_zero h hk1 hk
  | succ n ih =>
    intro k hk1 hk h0 h2
    obtain ⟨j, hj⟩ : ∃ j, (M.steps 1)[n]? = some j :=
      ⟨_, List.getElem?_eq_getElem (by have := hk 1; omega)⟩
    have hj1 := ne_of_letter hj
    fin_cases j
    · exact cReach_step (by decide) (by decide) (by decide) h hj ih h0 k hk1 hk rfl h2
    · exact absurd rfl hj1
    · exact cReach_step (a := 2) (b := 0) (by decide) (by decide) (by decide)
        (fun p q => by rw [M.symm]; exact h q p) hj (fun k h1 h2 h3 h4 => ih k h1 h2 h4 h3)
        h2 k hk1 hk rfl h0

/-- At a dead end with the plane empty, thread `1` is unfinished. -/
private theorem mid_unfinished (h : ∀ p q, ¬M.bad 0 2 p q) {k : Fin 3 → ℕ}
    (hd : DeadEnd M k) : k 1 < (M.steps 1).length := by
  refine lt_of_not_ge fun h1 => ?_
  obtain ⟨i, hi⟩ := hd.1
  obtain ⟨j, hj⟩ : ∃ j, (M.steps i)[k i]? = some j := ⟨_, List.getElem?_eq_getElem hi⟩
  refine hd.2 i ⟨j, hj, ?_⟩
  by_cases hj1 : j = 1
  · rw [hj1]
    exact not_bad_at_end i 1 _ h1
  · have hi1 : i ≠ 1 := by
      rintro rfl
      omega
    have hij := ne_of_letter hj
    revert hi1 hj1 hij
    fin_cases i <;> fin_cases j <;> simp
    · exact h _ _
    · rw [M.symm]
      exact h _ _

/-- At a dead end with the plane empty, if thread `1` waits against the side `a`, the projection
to `{a, 1}` is a dead end of that restriction. -/
private theorem deadEnd_side {a b : Fin 3} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (hfree : ∀ p q, ¬M.bad a b p q) {k : Fin 3 → ℕ} (hd : DeadEnd M k)
    (h1 : (M.steps 1)[k 1]? = some a) : DeadEnd (M.restrict (· ≠ b)) (M.proj (· ≠ b) k) := by
  refine deadEnd_proj ⟨1, hb.symm, (List.getElem?_eq_some_iff.mp h1).1⟩
    fun i hi => ⟨fun j hj => ?_, hd.2 i⟩
  rcases fin3_cases ha hb hab i with rfl | rfl | rfl
  · rintro rfl
    exact hd.2 a ⟨j, hj, hfree _ _⟩
  · rw [h1] at hj
    cases hj
    exact hab
  · exact absurd rfl hi

end Three

/-! ## Results -/

section Plane

variable (M : Maze (Fin 3))

/-- **Empty plane.** If threads `0` and `2` exclude nothing, a vector of the box is reached
exactly when the restrictions to `{0, 1}` and to `{1, 2}` reach its projections. -/
theorem cReach_iff_of_empty (h : ∀ p q, ¬M.bad 0 2 p q) {k : Fin 3 → ℕ}
    (hk : ∀ i, k i ≤ (M.steps i).length) :
    CReach M k ↔ CReach (M.restrict (· ≠ 2)) (M.proj (· ≠ 2) k) ∧
      CReach (M.restrict (· ≠ 0)) (M.proj (· ≠ 0) k) :=
  ⟨fun hr => ⟨cReach_proj M _ hr, cReach_proj M _ hr⟩,
    fun ⟨h0, h2⟩ => cReach_of_proj h _ k rfl hk h0 h2⟩

/-- Then the maze reaches a dead end exactly when one of the two restrictions does. -/
theorem deadEnd_iff_of_empty (h : ∀ p q, ¬M.bad 0 2 p q) :
    (∃ k, CReach M k ∧ DeadEnd M k) ↔
      (∃ k, CReach (M.restrict (· ≠ 2)) k ∧ DeadEnd (M.restrict (· ≠ 2)) k) ∨
      (∃ k, CReach (M.restrict (· ≠ 0)) k ∧ DeadEnd (M.restrict (· ≠ 0)) k) := by
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨j, hj⟩ : ∃ j, (M.steps 1)[k 1]? = some j :=
      ⟨_, List.getElem?_eq_getElem (mid_unfinished h hd)⟩
    have hj1 := ne_of_letter hj
    fin_cases j
    · exact Or.inl ⟨_, cReach_proj M _ hk,
        deadEnd_side (by decide) (by decide) (by decide) h hd hj⟩
    · exact absurd rfl hj1
    · exact Or.inr ⟨_, cReach_proj M _ hk, deadEnd_side (a := 2) (b := 0) (by decide)
        (by decide) (by decide) (fun p q => by rw [M.symm]; exact h q p) hd hj⟩
  · rintro (⟨k, hk, hd⟩ | ⟨k, hk, hd⟩)
    · obtain ⟨x, hx, hxd, -⟩ := deadEnd_of_restrict M _ ⟨k, hk, hd⟩
      exact ⟨x, hx, hxd⟩
    · obtain ⟨x, hx, hxd, -⟩ := deadEnd_of_restrict M _ ⟨k, hk, hd⟩
      exact ⟨x, hx, hxd⟩

end Plane

end Minerva.Process.Deadlock.Exclusion

/-- info: 'Minerva.Process.Deadlock.Exclusion.cReach_iff_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.cReach_iff_of_empty

/-- info: 'Minerva.Process.Deadlock.Exclusion.deadEnd_iff_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Exclusion.deadEnd_iff_of_empty
