import Minerva.Verification.PermittedObservationNormal

/-! Executable compilation from a finite dot domain and protected
pairs. A separate base rule may further restrict the proposed histories. -/

namespace Minerva.Verification.DotMapRekey.Display.Permission

variable {D : Type}

/-- A finite public list of pairs to conceal. -/
abbrev Pairs (D : Type) := List (State D × State D)

def protectedBy (pairs : Pairs D) (a b : State D) : Prop := (a, b) ∈ pairs

def admits (ds : List D) (pairs : Pairs D) (q : State D) : Bool :=
  let reply := fun s => ds.any (fun d => decide (merge s q d = live))
  pairs.all fun pair => reply pair.1 == reply pair.2

private theorem test_exact {ds : List D} (cover : ∀ d, d ∈ ds) (pairs : Pairs D) (q : State D) :
    admits ds pairs q ↔ Harmless (protectedBy pairs) q := by
  have reply (s : State D) : ds.any (fun d => decide (merge s q d = live)) ↔ Shows s q := by
    simp [List.any_eq_true, cover, Shows, Present]
  simp only [admits, List.all_eq_true, beq_iff_eq, Prod.forall, Harmless, protectedBy]
  exact forall_congr' fun a => forall_congr' fun b => forall_congr' fun _ =>
    ⟨fun eq => by rw [← reply, ← reply, eq], fun eq => Bool.eq_iff_iff.mpr
      ((reply a).trans (eq.trans (reply b).symm))⟩

namespace Table

variable [DecidableEq D] {ds : List D} {pairs : Pairs D}

/-- Enumerate the cube without requiring an order on dots. -/
private def cube : List D → List (State D)
  | [] => [empty]
  | d :: rest => (cube rest).flatMap fun q =>
      [Function.update q d .unseen, Function.update q d live, Function.update q d .removed]

private theorem exhaustive (cover : ∀ d, d ∈ ds) (q : State D) : q ∈ cube ds := by
  have fill (xs : List D) : ∃ t ∈ cube xs, ∀ d ∈ xs, t d = q d := by
    induction xs with
    | nil => exact ⟨empty, List.mem_singleton_self _, by simp⟩
    | cons d xs ih =>
      obtain ⟨t, mem, eq⟩ := ih
      refine ⟨Function.update t d (q d), List.mem_flatMap.mpr ⟨t, mem, ?_⟩, ?_⟩
      · cases q d with
        | unseen | removed => simp
        | live u => rw [Subsingleton.elim u ((), ())]; simp [live]
      · intro e h
        by_cases same : e = d
        · simp [same]
        · rw [Function.update_of_ne same]
          exact eq _ ((List.mem_cons.mp h).resolve_left same)
  obtain ⟨t, mem, same⟩ := fill ds
  rwa [show q = t from funext fun d => (same d (cover d)).symm]

private def height : Cell Unit Unit → Nat
  | .unseen => 0
  | .live _ => 1
  | .removed => 2

private def weight (ds : List D) (q : State D) : Nat :=
  (ds.map (fun d => height (q d))).sum

omit [DecidableEq D] in
private theorem grows (cover : ∀ d, d ∈ ds) {q m : State D} (strict : merge q m ≠ q) :
    weight ds q < weight ds (merge q m) := by
  have mono (d : D) : height (q d) ≤ height (merge q m d) := by
    unfold merge
    cases q d <;> cases m d <;> simp [height, Cell.merge]
  obtain ⟨d, diff⟩ := Function.ne_iff.mp strict
  have growsAt : height (q d) < height (merge q m d) := by
    unfold merge at diff ⊢
    cases a : q d <;> cases b : m d <;> simp [height, Cell.merge, a, b] at diff ⊢
  have bound (xs : List D) : weight xs q ≤ weight xs (merge q m) := by
    induction xs with
    | nil => exact le_rfl
    | cons e xs ih => exact Nat.add_le_add (mono e) ih
  have strictOn (xs : List D) (mem : d ∈ xs) : weight xs q < weight xs (merge q m) := by
    induction xs with
    | nil => contradiction
    | cons e xs ih =>
      rcases List.mem_cons.mp mem with rfl | member
      · exact Nat.add_lt_add_of_lt_of_le growsAt (bound xs)
      · exact Nat.add_lt_add_of_le_of_lt (mono e) (ih member)
  exact strictOn ds (cover d)

private def same (ds : List D) (q r : State D) : Bool :=
  ds.all (fun d => decide (q d = r d))

omit [DecidableEq D] in
private theorem same_iff (cover : ∀ d, d ∈ ds) (q r : State D) :
    same ds q r ↔ q = r := by
  simp only [same, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun eq => funext fun d => eq d (cover d), by rintro rfl _ _; rfl⟩

private def moves (ds : List D) : List (D × Bool) :=
  ds.flatMap fun d => [(d, false), (d, true)]

omit [DecidableEq D] in
private theorem listed (cover : ∀ d, d ∈ ds) (d : D) (b : Bool) : (d, b) ∈ moves ds := by
  exact List.mem_flatMap.mpr ⟨d, cover d, by cases b <;> simp⟩

private abbrev Row (D : Type) := List (D × Bool)

private def flags (enabled : Row D) : Flags D :=
  fun d b => enabled.contains (d, b)

private def row (ds : List D) (test : State D → Bool) (q : State D)
    (later : State D → Flags D) : Row D :=
  let children := moves ds
  children.filter fun x =>
    (test q == test (merge q (raise x.1 x.2))) &&
    children.all fun y =>
      let next := merge q (raise y.1 y.2)
      same ds next q || later next x.1 x.2

private theorem row_exact (cover : ∀ d, d ∈ ds) {q : State D} {later : State D → Flags D}
    (children : ∀ d b, merge q (raise d b) ≠ q →
      Accurate (protectedBy pairs) (merge q (raise d b)) (later (merge q (raise d b)))) :
    Accurate (protectedBy pairs) q (flags (row ds (admits ds pairs) q later)) := by
  intro d b
  rw [inert_iff]
  simp only [flags, row, List.contains_iff_mem, List.mem_filter, listed cover, true_and,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Prod.forall, Bool.or_eq_true, same_iff cover]
  apply and_congr
  · rw [← test_exact cover, ← test_exact cover]
    exact Bool.eq_iff_iff
  · constructor
    · intro ok e c strict
      exact (children e c strict d b).mp ((ok e c trivial).resolve_left strict)
    · intro ok e c _
      by_cases eq : merge q (raise e c) = q
      · exact Or.inl eq
      exact Or.inr ((children e c eq d b).mpr (ok e c eq))

private abbrev Rows (D : Type) := List (State D × Row D)

private def lookup (ds : List D) : Rows D → State D → Flags D
  | [], _ => fun _ _ => false
  | (q, enabled) :: rows, r => if same ds r q then flags enabled else lookup ds rows r

-- Materialize each mask once. A function returning flags can recompute
-- an entire subtree on every lookup.
private def build (ds : List D) (pairs : Pairs D) (xs : List (State D)) : Rows D :=
  xs.foldr (fun q later => (q, row ds (admits ds pairs) q (lookup ds later)) :: later) []

private def Closed (xs : List (State D)) : Prop :=
  ∀ q ∈ xs, ∀ d b, merge q (raise d b) ≠ q → merge q (raise d b) ∈ xs

private theorem build_exact (cover : ∀ d, d ∈ ds) (pairs : Pairs D)
    (xs : List (State D)) (ordered : xs.Pairwise (fun q r => weight ds q ≤ weight ds r))
    (closed : Closed xs) :
    ∀ q ∈ xs, Accurate (protectedBy pairs) q (lookup ds (build ds pairs xs) q) := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨later, sorted⟩ := List.pairwise_cons.mp ordered
    have tail : Closed rs := by
      intro q mem d b strict
      have larger := (later q mem).trans_lt (grows cover strict)
      exact (List.mem_cons.mp (closed q (List.mem_cons_of_mem _ mem) d b strict)).resolve_left
        (fun eq => larger.ne' (congrArg (weight ds) eq))
    intro q mem
    let rows := build ds pairs rs
    change Accurate _ _ (lookup ds ((r, row ds (admits ds pairs) r (lookup ds rows)) :: rows) q)
    rw [lookup]
    by_cases eq : q = r
    · subst q
      simp only [if_pos ((same_iff cover _ _).mpr rfl)]
      apply row_exact cover
      intro d b strict
      exact ih sorted tail _ ((List.mem_cons.mp (closed _ List.mem_cons_self d b strict)).resolve_left strict)
    · simp only [if_neg (mt (same_iff cover _ _).mp eq)]
      exact ih sorted tail _ ((List.mem_cons.mp mem).resolve_left eq)

/-- The sorted list is a topological order. All strict successors have
already been processed when the right fold reaches a cut. -/
def compile (ds : List D) (cover : ∀ d, d ∈ ds) (pairs : Pairs D) :
    Compiler (protectedBy pairs) :=
  let le := fun q r => decide (weight ds q ≤ weight ds r)
  let xs := (cube ds.dedup).mergeSort le
  fromFlags ds cover (admits ds pairs) (test_exact cover pairs) (lookup ds (build ds pairs xs)) (by
    have all (q : State D) : q ∈ xs := List.mem_mergeSort.mpr (exhaustive (by simpa using cover) q)
    have sorted : xs.Pairwise (fun q r => weight ds q ≤ weight ds r) := by
      have h := List.pairwise_mergeSort (le := le)
        (fun _ _ _ a b => decide_eq_true ((of_decide_eq_true a).trans (of_decide_eq_true b)))
        (fun a b => by simpa [le] using le_total (weight ds a) (weight ds b)) (cube ds.dedup)
      simpa only [le, decide_eq_true_eq] using h
    exact fun q => build_exact cover pairs xs sorted (fun _ _ _ _ _ => all _) q (all q))

private theorem unique_cube [Fintype D] (cover : ∀ d, d ∈ ds) : (cube ds.dedup).Nodup := by
  classical
  letI := Fintype.ofEquiv (Option Bool) ternary.symm
  have size (xs : List D) : (cube xs).length = 3 ^ xs.length := by
    induction xs with
    | nil => simp [cube]
    | cons d xs ih =>
      simp [cube, List.length_flatMap, List.map_const', List.sum_replicate, ih, pow_succ]
  have dots : ds.toFinset = Finset.univ := Finset.ext fun d => by simp [cover]
  have all : (cube ds.dedup).toFinset = Finset.univ :=
    Finset.ext fun q => by simp [exhaustive (ds := ds.dedup) (by simpa using cover) q]
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist _).eq_of_length
  rw [← List.card_toFinset, all, Finset.card_univ, size, ← List.card_toFinset, dots,
    Finset.card_univ]
  change Fintype.card (D → Cell Unit Unit) = _
  rw [Fintype.card_fun, Fintype.card_congr ternary, Fintype.card_option, Fintype.card_bool]

variable {R : State D → State D → Prop}

private def fixed (ds : List D) (C : Compiler R) : List (State D) :=
  (cube ds.dedup).filter fun q => C.test q && same ds (C.normal q) q

/-- Count harmless fixed points and include the initial class separately
if the empty message would be denied. -/
private def reachable (ds : List D) (C : Compiler R) : List (State D) :=
  if C.test empty then fixed ds C else C.normal empty :: fixed ds C

omit [DecidableEq D] in
private theorem normal_test (C : Compiler R) (q : State D) :
    C.test (C.normal q) ↔ Harmless R q := by
  rw [C.correct]
  simpa only [merge_empty] using C.preserves q empty

private theorem fixed_iff (cover : ∀ d, d ∈ ds) (C : Compiler R) (q : State D) :
    q ∈ fixed ds C ↔ Harmless R q ∧ C.normal q = q := by
  simp only [fixed, List.mem_filter, exhaustive (ds := ds.dedup) (by simpa using cover),
    true_and, Bool.and_eq_true, C.correct, same_iff cover]

private theorem mem_reachable (cover : ∀ d, d ∈ ds) (C : Compiler R) (q : State D) :
    q ∈ reachable ds C ↔ ∃ p, Possible R p ∧ C.normal p = q := by
  have keep (p) (ok : Harmless R p) : C.normal p ∈ fixed ds C :=
    (fixed_iff cover C _).mpr ⟨(C.correct _).mp ((normal_test C _).mpr ok),
      C.identifies _ _ (C.preserves p)⟩
  have fromFixed (h : q ∈ fixed ds C) : ∃ p, Possible R p ∧ C.normal p = q :=
    ⟨q, Or.inr ((fixed_iff cover C _).mp h).1, ((fixed_iff cover C _).mp h).2⟩
  unfold reachable
  split
  · next yes =>
    refine ⟨fromFixed, ?_⟩
    rintro ⟨p, rfl | safe, rfl⟩
    · exact keep _ ((C.correct _).mp yes)
    · exact keep _ safe
  · rw [List.mem_cons]
    refine ⟨fun h => h.elim (fun eq => ⟨empty, Or.inl rfl, eq.symm⟩) fromFixed, ?_⟩
    rintro ⟨p, rfl | safe, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (keep _ safe)

def size (ds : List D) (cover : ∀ d, d ∈ ds) (pairs : Pairs D) : Nat :=
  (reachable ds (compile ds cover pairs)).length

theorem size_exact [Fintype D] (cover : ∀ d, d ∈ ds) (pairs : Pairs D) :
    size ds cover pairs = Nat.card (Classes (protectedBy pairs)) := by
  classical
  let C := compile ds cover pairs
  have unique : (reachable ds C).Nodup := by
    have h : (fixed ds C).Nodup := (unique_cube cover).filter _
    unfold reachable
    split
    · exact h
    · next no =>
      refine List.nodup_cons.mpr ⟨fun mem => no ?_, h⟩
      have safe := ((fixed_iff cover C _).mp mem).1
      exact (C.correct _).mpr ((normal_test C _).mp ((C.correct _).mpr safe))
  let codes := (reachable ds C).toFinset
  have equiv : ↥codes ≃ C.Memory := Equiv.subtypeEquivRight (fun q => by
    change q ∈ (reachable ds C).toFinset ↔ _
    rw [List.mem_toFinset]
    exact mem_reachable cover C q)
  change (reachable ds C).length = _
  rw [← C.state_count, ← Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (List.toFinset_card_of_nodup unique).symm

end Table

variable {S I : Type} {R : State D → State D → Prop}

/-- Logical view of a stateful monitor behind a caller-supplied rule.
Only previously admitted messages enter the local history. -/
def Machine.enforce (M : Machine D S) (A : Rule D I) : Rule D I :=
  fun i h m => A i h m ∧ (M.run M.initial (h.reverse ++ [m])).isSome

private theorem snoc (q : State D) (ms : List (State D)) (m : State D) :
    Accepted R q (ms ++ [m]) ↔ Accepted R q ms ∧ Harmless R (merge (ms.foldl merge q) m) := by
  induction ms generalizing q with
  | nil => simp [Accepted]
  | cons x xs ih => simp only [List.cons_append, Accepted, ih, List.foldl_cons, and_assoc]

private theorem enforce_iff {M : Machine D S} (ok : M.Exact R) (A : Rule D I)
    (i : I) (h ms : List (State D)) (prior : Accepted R empty h.reverse) :
    Legal (M.enforce A) i h ms ↔ Legal (monitor A R) i h ms := by
  induction ms generalizing h with
  | nil => rfl
  | cons m ms ih =>
    simp only [Legal, Machine.enforce, ok _, snoc, and_iff_right prior, monitor,
      List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    apply and_congr_right
    intro step
    apply ih
    rw [List.reverse_cons, snoc]
    exact ⟨prior, step.2⟩

/-- The base rule may impose history-dependent restrictions. Keeping its
state separate preserves the maximality guarantee across adaptive copies. -/
theorem Machine.greatest_safe {M : Machine D S} (ok : M.Exact R) (A B : Rule D I) :
    Refines B (M.enforce A) ↔ Refines B A ∧ Safe B R := by
  rw [← greatest]
  unfold Refines
  exact forall_congr' fun i => forall_congr' fun ms =>
    imp_congr_right fun _ => enforce_iff ok A i [] ms trivial

theorem Machine.safe {M : Machine D S} (ok : M.Exact R) (A : Rule D I) :
    Refines (M.enforce A) A ∧ Safe (M.enforce A) R :=
  (Machine.greatest_safe ok A _).mp (fun _ _ accepted => accepted)

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Table.size_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Table.size_exact

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Machine.greatest_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Machine.greatest_safe

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Machine.safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Machine.safe
