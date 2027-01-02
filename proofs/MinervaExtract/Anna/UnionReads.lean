import Anna.ShapeReads

/-! Run alternatives in order. A rejected spelling leaves the same
    input for the next candidate, and the first match ends the search. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open Anna.Paths Anna.Spellings Anna.ShapeReads
open Anna.Integers (Input Reply)
open Anna.Search (Language)

namespace Anna.UnionReads

variable {T : Type}

abbrev choose (choices : Slice T) (read : T → Result Reply) :=
  anna.choice.first (BuiltinFn _ _) choices read

def Rejected (read : T → Result Reply) (xs : List T) :=
  ∀ x ∈ xs, read x = ok (.Err ())

def First (read : T → Result Reply) (xs : List T) : Reply → Prop
  | .Err _ => Rejected read xs
  | .Ok t => ∃ before x after, xs = before ++ x :: after ∧
      Rejected read before ∧ read x = ok (.Ok t)

theorem first_exact (choices : Slice T) (read : T → Result Reply)
    (total : ∀ x ∈ choices.val, ∃ r, read x = ok r) :
    ∃ r, choose choices read = ok r ∧ First read choices.val r := by
  let inv := fun i : Std.Usize =>
    i.val ≤ choices.val.length ∧ Rejected read (choices.val.take i.val)
  suffices run : choose choices read ⦃ r => First read choices.val r ⦄ from spec_imp_exists run
  unfold choose anna.choice.first anna.choice.first_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => choices.val.length - i.val)
  · rintro i ⟨le, seen⟩
    simp only [anna.choice.first_loop.body, BuiltinFn]
    by_cases lt : i < choices.len
    · have valid : i.val < choices.val.length := by simpa using lt
      obtain ⟨x, get, eq⟩ := spec_imp_exists (choices.index_usize_spec i valid)
      obtain ⟨r, answer⟩ := total x (by rw [eq]; exact List.getElem_mem _)
      simp only [lt, ite_true, get, answer, bind_tc_ok]
      cases r with
      | Ok t =>
        simp only [spec_ok]
        refine ⟨choices.val.take i.val, x, choices.val.drop (i.val + 1), ?_, seen, answer⟩
        rw [eq, ← List.drop_eq_getElem_cons valid, List.take_append_drop]
      | Err =>
        obtain ⟨next, add, delta⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            rw [UScalar.max_USize_eq]; exact valid.trans_le choices.length_ineq))
        have step : next.val = i.val + 1 := by simpa using delta
        simp only [add, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [step, List.take_succ_eq_append_getElem valid, ← eq]
        intro y member
        rcases List.mem_append.mp member with h | h
        · exact seen y h
        · obtain rfl := List.mem_singleton.mp h
          exact answer
    · have done : i.val = choices.val.length := by
        have : choices.val.length ≤ i.val := by simpa using lt
        omega
      simp only [lt, ite_false, spec_ok]
      simpa [done, First] using seen
  · exact ⟨Nat.zero_le _, by simp [Rejected]⟩

/-- info: 'Anna.UnionReads.first_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_exact

private theorem family (choices : Slice T) (read : T → Result Reply)
    (lang : T → Language) (xs : Bytes) {all : Language}
    (spec : all = fun word => ∃ x ∈ choices.val, lang x word)
    (agree : Agrees all xs)
    (child : ∀ x ∈ choices.val, ∃ r, read x = ok r ∧ Reads (lang x) xs r) :
    ∃ r, choose choices read = ok r ∧ Reads all xs r := by
  subst all
  obtain ⟨r, eval, first⟩ := first_exact choices read (by
    intro x mem
    obtain ⟨r, run, _⟩ := child x mem
    exact ⟨r, run⟩)
  refine ⟨r, eval, ?_⟩
  intro tail
  cases r with
  | Err =>
    refine iff_of_false (by simp) ?_
    rintro ⟨w, ⟨x, mem, word⟩, ok⟩
    obtain ⟨r, got, correct⟩ := child x mem
    rw [(correct tail).mpr ⟨w, word, ok⟩] at got
    rw [first x mem] at got
    cases got
  | Ok hit =>
    obtain ⟨before, x, after, split, _, found⟩ := first
    have mem : x ∈ choices.val := by rw [split]; simp
    obtain ⟨r, got, correct⟩ := child x mem
    rw [found] at got
    cases got
    obtain ⟨w, valid, good⟩ := (correct hit).mp rfl
    have ok : Hit (fun word => ∃ v ∈ choices.val, lang v word) xs hit :=
      ⟨w, ⟨x, mem, valid⟩, good⟩
    exact ⟨fun eq => by cases eq; exact ok, fun h => congrArg _ (agree ok h)⟩

variable {S F : Type} {src : Source S F} {s : S}

theorem any_of (limits : Writers.Limits src) (built : Built src s) {vs : Slice S}
    (kind : src.kind s = .AnyOf vs) (xs : Bytes) (read : S → Result Reply)
    (child : ∀ v ∈ vs.val, ∃ r, read v = ok r ∧ Reads (src.writes v) xs r) :
    ∃ r, choose vs read = ok r ∧ Reads (src.writes s) xs r := by
  apply family vs read src.writes xs _ (agreement limits built xs) child
  cases built with
  | node shape _ _ spec =>
    rw [← shape, kind] at spec
    exact spec

/-- info: 'Anna.UnionReads.any_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms any_of

theorem one_of (limits : Writers.Limits src) (built : Built src s) {keys : Slice Str}
    (kind : src.kind s = .Name keys) (xs : Bytes) (read : Str → Result Reply)
    (child : ∀ k ∈ keys.val, ∃ r, read k = ok r ∧ Reads (Names.Name (raw k)) xs r) :
    ∃ r, choose keys read = ok r ∧ Reads (src.writes s) xs r := by
  apply family keys read (fun k => Names.Name (raw k)) xs _ (agreement limits built xs) child
  cases built with
  | node shape _ _ spec =>
    rw [← shape, kind] at spec
    exact spec

/-- info: 'Anna.UnionReads.one_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_of

end Anna.UnionReads
