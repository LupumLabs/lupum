import Anna.FieldReads

/-! A nonnumeric value matches exactly a cut or a whole followed by
    the returned suffix. Its opening literal is consumed only once. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.FieldReads
open Anna.Integers (Input Reply)
open Anna.Search (Language comparable)

namespace Anna.FlatReads

def Reads (a : Language) (xs : Bytes) (r : Reply) : Prop :=
  ∀ t, r = .Ok t ↔ Hit a xs t

theorem plain {a : Language} {xs : Bytes} {r : Reply}
    (lead : ∀ w, a w → ¬ShapeReads.Numeric w) :
    Reads a xs r ↔ ShapeReads.Reads a xs r := by
  have h (t : Option Input) : Hit a xs t ↔ ShapeReads.Hit a xs t := by
    unfold Hit ShapeReads.Hit
    apply exists_congr
    intro w
    by_cases yes : a w
    · cases t <;> simp [Fits, ShapeReads.Match, lead w yes]
    · simp [yes]
  simp only [Reads, ShapeReads.Reads, h]

/-- info: 'Anna.FlatReads.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plain

def Ahead (front : Bytes) (a : Language) : Language :=
  fun xs => ∃ w, a w ∧ xs = front ++ w

def before (literal input : Input) (next : Input → Result Reply) : Result Reply := do
  let r ← anna.spelling.word literal input
  match r with
  | .Ok o =>
    match o with
    | none => ok r
    | some rest => next rest
  | .Err _ => ok r

private theorem prepend (front : Bytes) (a : Language) (xs : Bytes) (t : Option Input) :
    Hit (Ahead front a) (front ++ xs) t ↔ Hit a xs t := by
  constructor
  · rintro ⟨_, ⟨word, h, rfl⟩, fit⟩
    exact ⟨word, h, (FieldReads.prepend front t).mp fit⟩
  · rintro ⟨word, h, fit⟩
    exact ⟨_, ⟨word, h, rfl⟩, (FieldReads.prepend front t).mpr fit⟩

theorem before_exact (literal input : Input) (next : Input → Result Reply)
    {a : Language} (live : ∃ w, a w)
    (correct : ∀ rest, ∃ r, next rest = ok r ∧ Reads a rest.val r) :
    ∃ r, before literal input next = ok r ∧ Reads (Ahead literal.val a) input.val r := by
  obtain ⟨s, run, good⟩ := Keys.strip_exact literal input
  simp only [before, anna.spelling.word, run, bind_tc_ok]
  cases s with
  | Ok rest =>
    obtain ⟨r, step, read⟩ := correct rest
    change literal.val ++ rest.val = input.val at good
    exact ⟨r, step, by rw [← good]; exact fun t => (read t).trans (prepend _ _ _ t).symm⟩
  | Err stop =>
    cases stop with
    | Cut =>
      obtain ⟨pre, lt⟩ := good
      refine ⟨.Ok none, rfl, ?_⟩
      rintro (_ | tail)
      · obtain ⟨w, h⟩ := live
        exact iff_of_true rfl ⟨_, ⟨w, h, rfl⟩, pre.trans (List.prefix_append _ _), by simp; omega⟩
      · refine iff_of_false (by simp) ?_
        rintro ⟨_, ⟨w, _, rfl⟩, fit⟩
        change literal.val ++ w ++ tail.val = input.val at fit
        rw [← fit, List.length_append, List.length_append] at lt
        omega
    | Foreign =>
      refine ⟨.Err (), rfl, fun t => iff_of_false (by simp) ?_⟩
      rintro ⟨_, ⟨w, _, rfl⟩, fit⟩
      cases t with
      | none => exact good (comparable (List.prefix_append _ _) fit.1)
      | some tail => exact good (.inl ((List.prefix_append _ _).trans ⟨tail.val, fit⟩))

/-- info: 'Anna.FlatReads.before_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms before_exact

theorem word (literal input : Input) (non : ¬ShapeReads.Numeric literal.val) :
    ∃ r, anna.spelling.word literal input = ok r ∧ Reads (fun w => w = literal.val) input.val r := by
  obtain ⟨r, run, read⟩ := Keys.word_exact literal input non
  exact ⟨r, run, (plain (by rintro _ rfl; exact non)).mpr read⟩

/-- info: 'Anna.FlatReads.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word

end Anna.FlatReads
