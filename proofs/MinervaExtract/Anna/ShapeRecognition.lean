import Anna.NumericPrefixes

/-! A whole integer takes precedence over a possible longer spelling.
    UTF-8 preflight can reject before a recursive read. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix Anna.Paths Anna.Spellings
open Anna.Integers (Input Reply)
open Anna.Search (Language Admits)
open Anna.ShapeReads

namespace Anna.ShapeRecognition

def Exact (a : Language) (xs : Bytes) (answer : Prefix) : Prop :=
  (answer = .Whole ↔ a xs) ∧
  (answer = .Cut ↔ Admits a xs ∧ ¬ a xs) ∧
  (answer = .Foreign ↔ ¬ Admits a xs)

abbrev recognize (input : Input) (after : Input → Result Reply) :=
  anna.read.recognize (BuiltinFnOnce _ _) input after

private def empty : Input := ⟨[], Nat.zero_le _⟩

private theorem whole {a : Language} {xs : Bytes} {r : Reply} (reads : Reads a xs r) :
    r = .Ok (some empty) ↔ a xs := by
  rw [reads]
  simp [Hit, Match, empty, Integers.Stopped]

variable {S F : Type} {src : Source S F} {s : S}

theorem recognize_exact (limits : Writers.Limits src) (built : Built src s) (input : Input)
    (after : Input → Result Reply)
    (child : ∃ r, after input = ok r ∧ Reads (src.writes s) input.val r) :
    ∃ p, recognize input after = ok p ∧ Exact (src.writes s) input.val p := by
  obtain ⟨valid, preflight, text⟩ := Utf8.prefix_exact input
  change anna.json.is_text_so_far input = ok valid at preflight
  simp only [recognize, anna.read.recognize, BuiltinFnOnce, preflight, bind_tc_ok]
  cases valid with
  | false =>
    have no : ¬Admits (src.writes s) input.val := by
      rintro ⟨_, h, more, rfl⟩
      exact Bool.false_ne_true (text.mpr ⟨more, Syntax.element_text (Writers.elements limits built h)⟩)
    have bad : ¬src.writes s input.val := fun h => no ⟨_, h, List.prefix_refl _⟩
    exact ⟨.Foreign, rfl, by simp [Exact, no, bad]⟩
  | true =>
    obtain ⟨r, run, reads⟩ := child
    have yes : Admits (src.writes s) input.val ↔ r = .Ok (some empty) ∨ r = .Ok none := by
      rw [admits built, whole reads, reads none]
    simp only [ite_true, run, bind_tc_ok, Exact, yes, ← whole reads]
    rcases r with (_ | tail) | _
    · exact ⟨.Cut, rfl, by simp⟩
    · simp only [core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
      by_cases nil : tail = empty
      · subst tail
        exact ⟨.Whole, by simp [empty, Slice.length], by simp⟩
      · have ne : tail.length ≠ 0 := by simpa [empty, Slice.eq_iff, Slice.length] using nil
        exact ⟨.Foreign, by simp [ne], by simp [nil]⟩
    · exact ⟨.Foreign, rfl, by simp⟩

/-- info: 'Anna.ShapeRecognition.recognize_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recognize_exact

end Anna.ShapeRecognition
