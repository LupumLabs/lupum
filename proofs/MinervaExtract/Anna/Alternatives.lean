import Anna.Join

/-! Fold summaries of a nonempty family. The empty family has no
    witness, so attainment starts at the first visited item. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.common Anna.Overlap Anna.Pairs

namespace Anna.Alternatives

variable {T : Type}

def Union (spec : T → Outputs) (xs : List T) : Outputs :=
  fun a b => ∃ x ∈ xs, spec x a b

def Progress (spec : T → Outputs) (xs : List T) (c : Common) : Prop :=
  if xs.isEmpty then Stores c (.different 0) else Implements (Union spec xs) c

theorem more {spec : T → Outputs} {xs : List T} {x : T} {a b : Common}
    (prev : Progress spec xs a) (next : Implements (spec x) b) :
    ∃ c, a.or b = ok c ∧ Progress spec (xs ++ [x]) c := by
  have finish : ∀ c, Implements (fun i j => Union spec xs i j ∨ spec x i j) c →
      Progress spec (xs ++ [x]) c := by
    rintro c ⟨n, stored, exact_⟩
    simp [Progress]
    refine ⟨n, stored, exact_.congr ?_⟩
    intro i j
    simp [Union, or_and_right, exists_or]
  cases xs with
  | nil =>
    change Stores a (.different 0) at prev
    obtain ⟨xval, stored, impl⟩ := next
    obtain ⟨c, run, union⟩ := or_exact prev stored
    have zero : (Best.different 0).union xval = xval := by
      rcases xval with ⟨n, _ | m⟩ <;> simp [Best.union, Best.different]
    rw [zero] at union
    exact ⟨c, run, finish c ⟨_, union, impl.congr (by simp [Union])⟩⟩
  | cons y ys =>
    change Implements (Union spec (y :: ys)) a at prev
    obtain ⟨c, run, impl⟩ := choice_exact prev next
    exact ⟨c, run, finish c impl⟩

/-- info: 'Anna.Alternatives.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms more

abbrev fold (xs : Slice T) (compare : T → Result Common) :=
  anna.pair.best (BuiltinFn _ _) xs compare

theorem best (xs : Slice T) (nonempty : xs.val ≠ []) (spec : T → Outputs)
    (compare : T → Result Common)
    (each : ∀ x ∈ xs.val, ∃ c, compare x = ok c ∧ Implements (spec x) c) :
    ∃ c, fold xs compare = ok c ∧ Implements (Union spec xs.val) c := by
  let inv := fun s : Common × Std.Usize =>
    s.2.val ≤ xs.val.length ∧ Progress spec (xs.val.take s.2.val) s.1
  suffices run : fold xs compare ⦃ c => Implements (Union spec xs.val) c ⦄ from spec_imp_exists run
  simp only [fold, anna.pair.best, Common.diverge, bind_tc_ok, anna.pair.best_loop]
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => xs.val.length - s.2.val)
  · rintro ⟨c, i⟩ ⟨le, seen⟩
    change i.val ≤ xs.val.length at le
    change Progress spec (xs.val.take i.val) c at seen
    simp only [anna.pair.best_loop.body, BuiltinFn]
    by_cases lt : i < xs.len
    · have valid : i.val < xs.val.length := by simpa using lt
      obtain ⟨x, get, val⟩ := spec_imp_exists (xs.index_usize_spec i valid)
      obtain ⟨summary, run, exact_⟩ := each x (by rw [val]; exact List.getElem_mem _)
      obtain ⟨next, combine, ok⟩ := more seen exact_
      obtain ⟨j, inc, eq⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          rw [UScalar.max_USize_eq]; exact valid.trans_le xs.length_ineq))
      have succ : j.val = i.val + 1 := by simpa using eq
      simp only [lt, ite_true, get, run, combine, inc, bind_tc_ok, spec_ok]
      refine ⟨⟨show j.val ≤ xs.val.length by omega, ?_⟩, by omega⟩
      change Progress spec (xs.val.take j.val) next
      rw [succ, List.take_succ_eq_append_getElem valid, ← val]
      exact ok
    · have last : i.val = xs.val.length := by
        have : xs.val.length ≤ i.val := by simpa using lt
        omega
      simp only [lt, ite_false, spec_ok]
      simpa [last, Progress, nonempty] using seen
  · exact ⟨Nat.zero_le _, by simp [Progress, Stores, Best.different, sat]⟩

/-- info: 'Anna.Alternatives.best' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms best

end Anna.Alternatives
