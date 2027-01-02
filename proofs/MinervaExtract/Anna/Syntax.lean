import Anna.Grammar

/-! Compact syntax already implies Unicode validity, and a complete
    object cannot be extended to a different object. -/

set_option autoImplicit false

open Aeneas Aeneas.Std
open anna.json Anna.Paths Anna.Search Anna.Stack Anna.Grammar
open Anna.Numbers Anna.Atoms Anna.Strings
open Anna.Utf8 (Text text_append)

namespace Anna.Syntax

private def Plain (xs : Bytes) := ∀ b ∈ xs,
  b.val ≤ 127 ∧ b.val ≠ 34 ∧ b.val ≠ 44 ∧ b.val ≠ 93 ∧ b.val ≠ 125

private def Safe (k : Language) := ∀ ⦃xs⦄, k xs → Plain xs

private theorem one_safe {k : Language} (h : Safe k) (p : Std.U8 → Prop)
    (legal : ∀ b, p b → Plain [b]) : Safe (Numbers.One p k) := by
  rintro (_ | ⟨b, xs⟩) a
  · cases a
  intro c mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact legal _ a.1 _ (by simp)
  · exact h a.2 _ tail

private theorem digits_safe {k : Language} (h : Safe k) : Safe (Digits k) := by
  intro xs a
  induction a with
  | stop good => exact h good
  | more digit _ ih =>
    intro c mem
    rcases List.mem_cons.mp mem with rfl | tail
    · unfold Digit at digit
      omega
    · exact ih _ tail

private theorem number {xs : Bytes} (d : Decimal End xs) : Plain xs := by
  have digits {k : Language} (h : Safe k) : Safe (SomeDigits k) :=
    one_safe (digits_safe h) Digit (by simp [Digit, Plain]; omega)
  have stop : Safe End := by rintro _ rfl; simp [Plain]
  have n := digits stop
  have power : Safe (Power End) := by
    rintro _ (a | b)
    · exact n a
    · exact one_safe n _ (by simp [Plain]; omega) b
  have exp : Safe (Exponent End) := by
    rintro _ (a | b)
    · exact stop a
    · exact one_safe power _ (by simp [Plain]; omega) b
  have frac : Safe (Fraction (Exponent End)) := by
    rintro _ (a | b)
    · exact exp a
    · exact one_safe (digits exp) _ (by simp [Plain]; omega) b
  have unsigned : Safe (Unsigned (Fraction (Exponent End))) := by
    rintro _ (a | b)
    · exact one_safe frac _ (by simp [Plain]; omega) a
    · exact one_safe (digits_safe frac) _ (by simp [Plain]; omega) b
  rcases d with a | b
  · exact unsigned a
  · exact one_safe unsigned _ (by simp [Plain]; omega) b

private theorem spelling {x : Bytes} (a : Atom x) : Quoted none x ∨ Plain x := by
  rcases a with q | rfl | rfl | rfl | d
  · exact .inl q
  · right; simp [Plain, truth]
  · right; simp [Plain, falsity]
  · right; simp [Plain, null_]
  · exact .inr (number d)

private theorem escaped {x : Bytes} (a : Escapes.Escape x) : Text x := by
  cases a with
  | short h => exact .one (by unfold Escapes.Short at h; omega) .empty
  | control h =>
    have high := h.1
    have low := h.2.1
    unfold Escapes.High at high
    unfold Escapes.Hex at low
    exact .one (by decide) (.one (by decide) (.one (by decide)
      (.one (by omega) (.one (by omega) .empty))))

private theorem quoted {cap : Option Nat} {x : Bytes} (h : Quoted cap x) : Text x := by
  cases x with
  | nil => cases h
  | cons b xs =>
    obtain ⟨rfl, body⟩ := h
    apply Text.one (by decide)
    induction body with
    | close => exact .one (by decide) .empty
    | @more _ x xs _ c _ ih =>
      apply (text_append _ _).mpr ih
      cases x with
      | nil => cases c
      | cons b ys =>
        rcases c with ⟨_, plain⟩ | ⟨rfl, code⟩
        · exact plain.1
        · exact .one (by decide) (escaped code)

private theorem atom {x : Bytes} (h : Atom x) : Text x := by
  rcases spelling h with q | plain
  · exact quoted q
  · clear h
    induction x with
    | nil => exact .empty
    | cons b xs ih =>
      exact .one (plain b (by simp)).1 (ih (fun c hc => plain c (List.mem_cons_of_mem _ hc)))

private theorem rest_text {s : List Bool} {w : Want} {xs : Bytes} (h : Rest s w xs) : Text xs := by
  induction h with
  | done => exact .empty
  | @close a _ _ _ _ _ ih => exact .one (by cases a <;> decide) ih
  | comma _ ih | colon _ ih | object _ _ _ ih | array _ _ _ ih => exact .one (by decide) ih
  | key _ word _ ih => exact (text_append (quoted word) _).mpr ih
  | scalar _ word _ ih => exact (text_append (atom word) _).mpr ih

theorem object_text {xs : Bytes} (h : Object xs) : Text xs := by
  cases xs with
  | nil => cases h
  | cons b ys =>
    obtain ⟨rfl, rest⟩ := h
    exact .one (by decide) (rest_text rest)

/-- info: 'Anna.Syntax.object_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object_text

private theorem next_nonempty {a : Bool} {s : List Bool} : ¬ Rest (a :: s) .Next [] := by
  intro h
  generalize eq : ([] : Bytes) = ys at h
  cases h with
  | close | comma => cases eq
  | key k => simp [Key] at k
  | scalar v | object v | array v => simp [Value] at v

private theorem atom_limit {x rest : Bytes} {d : Std.U8} (small : Atom x)
    (big : Atom (x ++ d :: rest)) :
    d.val ≠ 44 ∧ d.val ≠ 93 ∧ d.val ≠ 125 := by
  rcases spelling big with q | plain
  · rcases spelling small with q' | plain
    · have impossible := Strings.prefix_free _ _ _ q' q (List.prefix_append _ _)
      have len := congrArg List.length impossible
      simp at len
    · cases x with
      | nil => exact False.elim (Atoms.nonempty small)
      | cons c xs => exact False.elim ((plain c (by simp)).2.1 (by rw [q.1]; rfl))
  · have := plain d (by simp)
    omega

/-- An atom cannot absorb the delimiter of the next component. -/
private theorem before {x y xs ys : Bytes} {s : List Bool} {a : Bool}
    (small : Atom x) (big : Atom y) (tail : Rest (a :: s) .Next xs) (extra : Bytes)
    (pre : x <+: y) (eq : x ++ (xs ++ extra) = y ++ ys) : x = y := by
  obtain ⟨(_ | ⟨b, zs⟩), rfl⟩ := pre
  · simp
  have delim : b.val = 44 ∨ b.val = 93 ∨ b.val = 125 := by
    rw [List.append_assoc] at eq
    cases xs with
    | nil => exact (next_nonempty tail).elim
    | cons c rest =>
      obtain ⟨rfl, _⟩ := List.cons.inj (List.append_cancel_left eq)
      exact delimited _ _ _ tail
  have := atom_limit small big
  omega

private theorem after_atom {x xs : Bytes} {s : List Bool} {a : Bool}
    (word : Atom x) (tail : Rest (a :: s) .Next xs)
    (cut : Strict (Cat Atom (Rest (a :: s) .Next)) (x ++ xs)) :
    Strict (Rest (a :: s) .Next) xs := by
  rw [strict_iff] at cut ⊢
  obtain ⟨b, bs, y, ys, eq, hy, rest⟩ := cut
  rw [List.append_assoc] at eq
  have p : x <+: y ++ ys := ⟨xs ++ b :: bs, eq⟩
  have q : y <+: y ++ ys := ⟨ys, rfl⟩
  have same : x = y := by
    rcases comparable p q with h | h
    · exact before word hy tail (b :: bs) h eq
    · exact (before hy word rest [] h (by simpa using eq.symm)).symm
  subst y
  exact ⟨b, bs, (List.append_cancel_left eq).symm ▸ rest⟩

private theorem after_key {x xs : Bytes} {k : Language} (word : Quoted none x)
    (cut : Strict (Cat (Quoted none) k) (x ++ xs)) : Strict k xs := by
  rw [strict_iff] at cut ⊢
  obtain ⟨b, bs, y, ys, eq, hy, rest⟩ := cut
  rw [List.append_assoc] at eq
  have p : x ++ (xs ++ b :: bs) <+: y ++ ys := by rw [eq]
  obtain ⟨rfl, _⟩ := split_left (Strings.prefix_free _) word hy p
  exact ⟨b, bs, (List.append_cancel_left eq).symm ▸ rest⟩

private theorem complete {s : List Bool} {w : Want} {xs : Bytes}
    (h : Rest s w xs) (atRoot : s = [] → w = .Next) : ¬ Strict (Rest s w) xs := by
  induction h with
  | done => exact Grammar.done _
  | close end_ _ ih =>
    exact fun cut => ih (fun _ => rfl) ((closing ⟨end_, rfl⟩).mp cut)
  | @comma a s xs _ ih =>
    have no : ¬Ends a .Next 44#u8 := by cases a <;> simp [Ends, closer]
    exact fun cut => ih (by simp) ((inside no).mp cut).2
  | @colon s xs _ ih =>
    cases s with
    | nil => cases atRoot rfl
    | cons a s =>
      have no : ¬Ends a .Colon 58#u8 := by simp [Ends, Endable]
      exact fun cut => ih (by simp) ((inside no).mp cut).2
  | @key s w x xs key q _ ih =>
    cases s with
    | nil => rw [atRoot rfl] at key; simp [Key] at key
    | cons a s =>
      cases x with
      | nil => cases q
      | cons b bs =>
        have no : ¬Ends a w b := by rw [q.1]; cases a <;> simp [Ends, closer]
        intro cut
        have got := (inside no).mp cut
        apply ih (by simp)
        apply after_key q
        rcases key with rfl | rfl <;> exact got
  | @scalar s w x xs v value tail ih =>
    cases s with
    | nil => rw [atRoot rfl] at v; simp [Value] at v
    | cons a s =>
      cases x with
      | nil => exact (Atoms.nonempty value).elim
      | cons b bs =>
        have start := Atoms.head value
        unfold Digit at start
        have notObj : b ≠ 123#u8 := by simp [UScalar.eq_equiv]; omega
        have notArr : b ≠ 91#u8 := by simp [UScalar.eq_equiv]; omega
        have no : ¬ Ends a w b := by
          rintro ⟨_, rfl⟩
          cases a <;> simp [closer] at start
        intro cut
        have got := (inside no).mp cut
        apply ih (fun _ => rfl)
        apply after_atom value tail
        rcases v with rfl | rfl <;> simp only [Inside, notObj, notArr, ite_false] at got <;> exact got
  | @object s w xs v _ _ ih =>
    cases s with
    | nil => rw [atRoot rfl] at v; simp [Value] at v
    | cons a s =>
      have no : ¬ Ends a w 123#u8 := by cases a <;> simp [Ends, closer]
      intro cut
      apply ih (by simp)
      have got := (inside no).mp cut
      rcases v with rfl | rfl <;> simp [Inside] at got <;> exact got.2
  | @array s w xs v _ _ ih =>
    cases s with
    | nil => rw [atRoot rfl] at v; simp [Value] at v
    | cons a s =>
      have no : ¬ Ends a w 91#u8 := by cases a <;> simp [Ends, closer]
      intro cut
      apply ih (by simp)
      have got := (inside no).mp cut
      rcases v with rfl | rfl <;> simp [Inside] at got <;> exact got.2

theorem no_extension {x input : Bytes} (obj : Object x) (p : x <+: input) :
    ¬ Strict Object input := by
  rintro ⟨y, whole, pre, lt⟩
  have short : Strict Object x := ⟨_, whole, p.trans pre, lt_of_le_of_lt p.length_le lt⟩
  cases x with
  | nil => cases obj
  | cons b bs =>
    obtain ⟨rfl, tail⟩ := obj
    apply complete tail (by simp)
    simpa [strict_iff, Object] using short

/-- info: 'Anna.Syntax.no_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_extension

/-- One compact JSON value, without an enclosing record or comma. -/
def Element : Language
  | [] => False
  | b :: xs => Atom (b :: xs) ∨ (b = 91#u8 ∧ Rest [true] .ValueOrEnd xs) ∨
      (b = 123#u8 ∧ Rest [false] .KeyOrEnd xs)

theorem element_text {xs : Bytes} (h : Element xs) : Text xs := by
  cases xs with
  | nil => cases h
  | cons b ys =>
    rcases h with scalar | ⟨rfl, array⟩ | ⟨rfl, object⟩
    · exact atom scalar
    · exact .one (by decide) (rest_text array)
    · exact .one (by decide) (rest_text object)

/-- info: 'Anna.Syntax.element_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms element_text

private theorem extension {x rest : Bytes} {d : Std.U8} (small : Element x)
    (big : Element (x ++ d :: rest)) :
    Atom x ∧ Atom (x ++ d :: rest) := by
  cases x with
  | nil => cases small
  | cons a xs =>
    have container {s : Bool} {w : Want} (left : Rest [s] w xs)
        (right : Rest [s] w (xs ++ d :: rest)) : False :=
      complete left (by simp) ⟨_, right, List.prefix_append _ _, by simp⟩
    have atom_start {ys : Bytes} (word : Atom (a :: ys)) : a ≠ 91#u8 ∧ a ≠ 123#u8 := by
      have h := Atoms.head word
      simp only [Digit] at h
      simp [UScalar.eq_equiv]
      omega
    rw [List.cons_append, Element] at big
    rcases small with word | ⟨rfl, array⟩ | ⟨rfl, obj⟩
    · exact ⟨word, big.resolve_right fun h =>
        h.elim (fun eq => (atom_start word).1 eq.1) (fun eq => (atom_start word).2 eq.1)⟩
    · rcases big with word | ⟨_, longer⟩ | ⟨eq, _⟩
      · exact ((atom_start word).1 rfl).elim
      · exact (container array longer).elim
      · cases eq
    · rcases big with word | ⟨eq, _⟩ | ⟨_, longer⟩
      · exact ((atom_start word).2 rfl).elim
      · cases eq
      · exact (container obj longer).elim

/-- A whole element can continue only if it started as a number. -/
theorem extendible {b d : Std.U8} {xs rest : Bytes} (small : Element (b :: xs))
    (big : Element ((b :: xs) ++ d :: rest)) : b.val = 45 ∨ Digit b := by
  obtain ⟨left, right⟩ := extension small big
  by_contra no
  have notNumber (ys : Bytes) : ¬ Decimal End (b :: ys) := by
    intro dec
    apply no
    simp [Decimal, Optional, Unsigned, Numbers.One] at dec
    unfold Digit
    omega
  simp only [List.cons_append, Atom, notNumber, or_false] at left right
  rcases left with q | lit | lit | lit
  · have eq := q.1
    subst b
    simp [truth, falsity, null_] at right
    have same := Strings.prefix_free none _ _ q right (List.prefix_append _ _)
    simpa using congrArg List.length same
  all_goals
    cases lit
    simp [Quoted, truth, falsity, null_] at right

/-- info: 'Anna.Syntax.extendible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extendible

/-- A complete element followed by a delimiter cannot be a longer element.
    This also covers numbers, which are not prefix-free. -/
theorem element_limit {x rest : Bytes} {d : Std.U8} (small : Element x)
    (big : Element (x ++ d :: rest)) :
    d.val ≠ 44 ∧ d.val ≠ 93 ∧ d.val ≠ 125 := by
  obtain ⟨a, b⟩ := extension small big
  exact atom_limit a b

/-- info: 'Anna.Syntax.element_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms element_limit

end Anna.Syntax
