/-!
# Header readers

Models of the two module-header readers of Lean 4.31.0 and of the identifier predicates
of an unlanded Rust port, on core Lean 4.31.0 with no imports. The Lean identifier
predicates are restated and tied to the core definitions by `rfl`; every reader below is a
model defined in this file, and nothing here runs or proves anything about the production
readers. The README lists the sources by hash and states each hypothesis with its theorem.

Inputs are `List Char`. The reference sources step through `String` positions one `Char`
at a time (`String.Pos.Raw.next`), so a list of characters transcribes them without a UTF-8
layer; positions are the remaining suffix. Byte lengths enter once, in the elaborator
model's identifier-versus-token tie, through `Char.utf8Size`.
-/

namespace HeaderReaders

/-! ## 1. Identifier characters -/

/-- `isLetterLike`, restated from `Init/Meta/Defs.lean`. -/
def leanLetterLike (c : Char) : Bool :=
  (0x3b1  ≤ c.val && c.val ≤ 0x3c9 && c.val ≠ 0x3bb) ||
  (0x391  ≤ c.val && c.val ≤ 0x3A9 && c.val ≠ 0x3A0 && c.val ≠ 0x3A3) ||
  (0x3ca  ≤ c.val && c.val ≤ 0x3fb) ||
  (0x1f00 ≤ c.val && c.val ≤ 0x1ffe) ||
  (0x2100 ≤ c.val && c.val ≤ 0x214f) ||
  (0x1d49c ≤ c.val && c.val ≤ 0x1d59f) ||
  (0x00c0 ≤ c.val && c.val ≤ 0x00ff && c.val ≠ 0x00d7 && c.val ≠ 0x00f7) ||
  (0x0100 ≤ c.val && c.val ≤ 0x017f)

/-- `isSubScriptAlnum`, restated from `Init/Meta/Defs.lean`. -/
def leanSubScriptAlnum (c : Char) : Bool :=
  (0x2080 ≤ c.val && c.val ≤ 0x2089) ||
  (0x2090 ≤ c.val && c.val ≤ 0x209c) ||
  (0x1d62 ≤ c.val && c.val ≤ 0x1d6a) ||
  c.val == 0x2c7c

/-- `isIdFirst`, restated from `Init/Meta/Defs.lean`. -/
def leanIdFirst (c : Char) : Bool :=
  c.isAlpha || c = '_' || leanLetterLike c

/-- `isIdRest`, restated from `Init/Meta/Defs.lean`. -/
def leanIdRest (c : Char) : Bool :=
  c.isAlphanum || c = '_' || c = '\'' || c == '!' || c == '?' || leanLetterLike c ||
    leanSubScriptAlnum c

/-- The restatements are the core definitions, by `rfl`. -/
theorem leanLetterLike_is_core (c : Char) : leanLetterLike c = Lean.isLetterLike c := rfl
theorem leanSubScriptAlnum_is_core (c : Char) :
    leanSubScriptAlnum c = Lean.isSubScriptAlnum c := rfl
theorem leanIdFirst_is_core (c : Char) : leanIdFirst c = Lean.isIdFirst c := rfl
theorem leanIdRest_is_core (c : Char) : leanIdRest c = Lean.isIdRest c := rfl

/-- `letter_like` of the Rust port, read from `name.rs` (see README), over the code point. -/
def rustLetterLike (c : Char) : Bool :=
  let n := c.toNat
  ((0x3b1 ≤ n && n ≤ 0x3c9) && n != 0x3bb) ||
  ((0x391 ≤ n && n ≤ 0x3a9) && n != 0x3a0 && n != 0x3a3) ||
  (0x3ca ≤ n && n ≤ 0x3fb) || (0x1f00 ≤ n && n ≤ 0x1ffe) ||
  (0x2100 ≤ n && n ≤ 0x214f) || (0x1d49c ≤ n && n ≤ 0x1d59f) ||
  ((0xc0 ≤ n && n ≤ 0xff) && n != 0xd7 && n != 0xf7) || (0x100 ≤ n && n ≤ 0x17f)

/-- `id_first` of the Rust port. -/
def rustIdFirst (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95 || rustLetterLike c

/-- `id_rest` of the Rust port as read, with one range `0x2080..=0x209c`. -/
def rustIdRestOld (c : Char) : Bool :=
  let n := c.toNat
  rustIdFirst c || (48 ≤ n && n ≤ 57) || n == 39 || n == 33 || n == 63 ||
  (0x2080 ≤ n && n ≤ 0x209c) || (0x1d62 ≤ n && n ≤ 0x1d6a) || n == 0x2c7c

/-- `id_rest` with that range split as in `isSubScriptAlnum`. -/
def rustIdRestFixed (c : Char) : Bool :=
  let n := c.toNat
  rustIdFirst c || (48 ≤ n && n ≤ 57) || n == 39 || n == 33 || n == 63 ||
  (0x2080 ≤ n && n ≤ 0x2089) || (0x2090 ≤ n && n ≤ 0x209c) ||
  (0x1d62 ≤ n && n ≤ 0x1d6a) || n == 0x2c7c

private theorem char_eq_iff (c d : Char) : c = d ↔ c.toNat = d.toNat :=
  ⟨fun e => e ▸ rfl, fun e => Char.ext (UInt32.toNat_inj.mp e)⟩

theorem rustIdFirst_eq_leanIdFirst (c : Char) : rustIdFirst c = leanIdFirst c := by
  simp only [rustIdFirst, rustLetterLike, leanIdFirst, leanLetterLike, Char.isAlpha,
    Char.isUpper, Char.isLower, char_eq_iff, Char.toNat, UInt32.le_iff_toNat_le, ne_eq,
    UInt32.toNat_inj.symm]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq]
  generalize c.val.toNat = n
  simp <;> omega

theorem rustIdRestFixed_eq_leanIdRest (c : Char) : rustIdRestFixed c = leanIdRest c := by
  simp only [rustIdRestFixed, rustIdFirst, rustLetterLike, leanIdRest, leanLetterLike,
    leanSubScriptAlnum, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
    Char.isDigit, char_eq_iff, Char.toNat, UInt32.le_iff_toNat_le, ne_eq,
    UInt32.toNat_inj.symm]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq,
    char_eq_iff, Char.toNat, UInt32.toNat_inj.symm]
  generalize c.val.toNat = n
  simp
  omega

/-- The old predicate is `isIdRest` widened by U+208A to U+208F. -/
theorem rustIdRestOld_eq_widened (c : Char) :
    rustIdRestOld c = (leanIdRest c || (0x208a ≤ c.toNat && c.toNat ≤ 0x208f)) := by
  simp only [rustIdRestOld, rustIdFirst, rustLetterLike, leanIdRest, leanLetterLike,
    leanSubScriptAlnum, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
    Char.isDigit, char_eq_iff, Char.toNat, UInt32.le_iff_toNat_le, ne_eq,
    UInt32.toNat_inj.symm]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    ne_eq, char_eq_iff, Char.toNat, UInt32.toNat_inj.symm]
  generalize c.val.toNat = n
  simp
  omega

/-- `isIdRest` rejects U+208A to U+208F. -/
theorem leanIdRest_rejects_208a_to_208f (c : Char) (h1 : 0x208a ≤ c.toNat)
    (h2 : c.toNat ≤ 0x208f) : leanIdRest c = false := by
  rw [← Bool.not_eq_true]
  simp only [leanIdRest, leanLetterLike, leanSubScriptAlnum, Char.isAlphanum, Char.isAlpha,
    Char.isUpper, Char.isLower, Char.isDigit, char_eq_iff, UInt32.le_iff_toNat_le, ne_eq,
    UInt32.toNat_inj.symm, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  simp only [Char.toNat] at h1 h2 ⊢
  generalize c.val.toNat = n at h1 h2 ⊢
  simp
  omega

/-- The old predicate and `isIdRest` differ at `c` iff `c` is U+208A to U+208F. -/
theorem rustIdRestOld_ne_iff (c : Char) :
    rustIdRestOld c ≠ leanIdRest c ↔ 0x208a ≤ c.toNat ∧ c.toNat ≤ 0x208f := by
  rw [rustIdRestOld_eq_widened]
  constructor
  · intro hne
    apply Classical.byContradiction
    intro hr
    apply hne
    have : (0x208a ≤ c.toNat && c.toNat ≤ 0x208f) = false := by
      cases h : (0x208a ≤ c.toNat && c.toNat ≤ 0x208f)
      · rfl
      · exfalso; apply hr; simpa using h
    simp [this]
  · intro hr
    have hl := leanIdRest_rejects_208a_to_208f c hr.1 hr.2
    have : (0x208a ≤ c.toNat && c.toNat ≤ 0x208f) = true := by simp [hr.1, hr.2]
    simp [hl, this]

/-- U+208A SUBSCRIPT PLUS SIGN: the old predicate admits it, `isIdRest` does not. -/
theorem rustIdRestOld_admits_208a :
    rustIdRestOld '₊' = true ∧ leanIdRest '₊' = false := by
  decide +kernel

/-- A reader consults its predicate only at characters of its input. -/
def LocalIn {α : Type} (R : (Char → Bool) → List Char → α) : Prop :=
  ∀ p q w, (∀ c ∈ w, p c = q c) → R p w = R q w

/-- On words over characters where two predicates agree, every reader local in its
predicate returns the same result with either predicate, for every such word. -/
theorem agreeing_alphabet_cannot_distinguish {α : Type} (R : (Char → Bool) → List Char → α)
    (hR : LocalIn R) (p q : Char → Bool) (A : Char → Prop) (hA : ∀ c, A c → p c = q c)
    (w : List Char) (hw : ∀ c ∈ w, A c) : R p w = R q w :=
  hR p q w (fun c hc => hA c (hw c hc))

/-- Pointwise application is local, so a list of probes over such an alphabet reads alike. -/
theorem map_is_local : LocalIn (fun p (w : List Char) => w.map p) := by
  intro p q w h
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h c (by simp), ih (fun d hd => h d (by simp [hd]))⟩

/-- The non-ASCII characters of the draft fuzzer's piece arrays (see README). -/
def fuzzNonAscii : List Char :=
  ['₁', '←', '⟨', 'α', '«', '»', '﻿']

/-- Every ASCII character and each of those seven lies where the old and the Lean
predicates agree. -/
theorem fuzz_alphabet_in_agreement_set :
    (List.range 128).all (fun n => rustIdRestOld (Char.ofNat n) == leanIdRest (Char.ofNat n)) ∧
    fuzzNonAscii.all (fun c => rustIdRestOld c == leanIdRest c) := by
  decide +kernel

/-! ## 2. Comment scanners -/

/-- The end of a block-comment scan: `closed rest` after the closer, or `unterminated pos`
at the position where the scanner reports an unterminated comment. -/
inductive Scan where
  | closed (rest : List Char)
  | unterminated (pos : List Char)
  deriving DecidableEq, Repr

/-- The text after the closer, if the comment closes. -/
def Scan.rest? : Scan → Option (List Char)
  | .closed r => some r
  | .unterminated _ => none

/-- Model of Lake's `ParseImports.finishCommentBlock` on the text after the opener and its
stepped-over character: `.closed rest` after the closer, `.unterminated pos` where it reports an
unterminated comment. After a `-` not followed by `/` it steps over the next character. -/
def kFin : Nat → List Char → Scan
  | _, [] => .unterminated []
  | _, ['-'] => .unterminated ['-']
  | n, '-' :: '/' :: r => if n == 1 then .closed r else kFin (n - 1) r
  | n, '-' :: _ :: r => kFin n r
  | _, ['/'] => .unterminated ['/']
  | n, '/' :: '-' :: r => kFin (n + 1) r
  | n, '/' :: r => kFin n r
  | n, _ :: r => kFin n r

/-- Model of the elaborator's `Parser.finishCommentBlock`: after a `-` not followed by
`/` it reads the next character again. -/
def pFin : Nat → List Char → Scan
  | _, [] => .unterminated []
  | _, ['-'] => .unterminated ['-']
  | n, '-' :: '/' :: r => if n == 1 then .closed r else pFin (n - 1) r
  | n, '-' :: r => pFin n r
  | _, ['/'] => .unterminated ['/']
  | n, '/' :: '-' :: r => pFin (n + 1) r
  | n, '/' :: r => pFin n r
  | n, _ :: r => pFin n r

/-- Neither hyphen-slash nor slash-hyphen occurs as adjacent characters. -/
def noDelim : List Char → Bool
  | '-' :: '/' :: _ => false
  | '/' :: '-' :: _ => false
  | _ :: r => noDelim r
  | [] => true

theorem noDelim_tail {c : Char} {r : List Char} (h : noDelim (c :: r) = true) :
    noDelim r = true := by
  match c, r with
  | '-', '/' :: _ => simp [noDelim] at h
  | '/', '-' :: _ => simp [noDelim] at h
  | c, [] => rfl
  | c, d :: r =>
    unfold noDelim at h
    split at h <;> first | exact h | simp_all

theorem kFin_dash (n : Nat) (d : Char) (r : List Char) (hd : d ≠ '/') :
    kFin n ('-' :: d :: r) = kFin n r := by
  simp [kFin]

theorem kFin_slash (n : Nat) (d : Char) (r : List Char) (hd : d ≠ '-') :
    kFin n ('/' :: d :: r) = kFin n (d :: r) := by
  simp [kFin, hd]

theorem kFin_other (n : Nat) (c : Char) (r : List Char) (h1 : c ≠ '-') (h2 : c ≠ '/') :
    kFin n (c :: r) = kFin n r := by
  cases r with
  | nil => simp [kFin, h1, h2]
  | cons d r => simp [kFin, h1, h2]

theorem pFin_dash (n : Nat) (d : Char) (r : List Char) (hd : d ≠ '/') :
    pFin n ('-' :: d :: r) = pFin n (d :: r) := by
  simp [pFin, hd]

theorem pFin_slash (n : Nat) (d : Char) (r : List Char) (hd : d ≠ '-') :
    pFin n ('/' :: d :: r) = pFin n (d :: r) := by
  simp [pFin, hd]

theorem pFin_other (n : Nat) (c : Char) (r : List Char) (h1 : c ≠ '-') (h2 : c ≠ '/') :
    pFin n (c :: r) = pFin n r := by
  cases r with
  | nil => simp [pFin, h1, h2]
  | cons d r => simp [pFin, h1, h2]

/-! ### C1: a flat body closes both scanners at the same place -/

/-- After a body with no adjacent hyphen-slash or slash-hyphen whose last character is
neither a hyphen nor a slash, the model of Lake's scanner reaches the closer that follows. -/
theorem kFin_flat : ∀ (n : Nat) (b t : List Char), noDelim b = true →
    b.getLast? ≠ some '-' → b.getLast? ≠ some '/' →
    kFin n (b ++ '-' :: '/' :: t) = kFin n ('-' :: '/' :: t)
  | _, [], _, _, _, _ => rfl
  | n, [c], t, _, h1, h2 => by
    have h1' : c ≠ '-' := fun e => h1 (by simp [e])
    have h2' : c ≠ '/' := fun e => h2 (by simp [e])
    simp only [List.cons_append, List.nil_append]
    exact kFin_other n c _ h1' h2'
  | n, c :: d :: b, t, hb, h1, h2 => by
    have hl1 : (d :: b).getLast? ≠ some '-' := by simpa [List.getLast?_cons_cons] using h1
    have hl2 : (d :: b).getLast? ≠ some '/' := by simpa [List.getLast?_cons_cons] using h2
    have hdb : noDelim (d :: b) = true := noDelim_tail hb
    simp only [List.cons_append]
    by_cases hc1 : c = '-'
    · subst hc1
      have hd : d ≠ '/' := by intro e; subst e; simp [noDelim] at hb
      rw [kFin_dash n d _ hd]
      cases b with
      | nil =>
        have : d ≠ '-' := fun e => hl1 (by simp [e])
        rfl
      | cons e b =>
        have hl1' : (e :: b).getLast? ≠ some '-' := by simpa [List.getLast?_cons_cons] using hl1
        have hl2' : (e :: b).getLast? ≠ some '/' := by simpa [List.getLast?_cons_cons] using hl2
        exact kFin_flat n (e :: b) t (noDelim_tail hdb) hl1' hl2'
    · by_cases hc2 : c = '/'
      · subst hc2
        have hd : d ≠ '-' := by intro e; subst e; simp [noDelim] at hb
        rw [kFin_slash n d _ hd]
        exact kFin_flat n (d :: b) t hdb hl1 hl2
      · rw [kFin_other n c _ hc1 hc2]
        exact kFin_flat n (d :: b) t hdb hl1 hl2

/-- The same for the model of the elaborator's scanner. -/
theorem pFin_flat : ∀ (n : Nat) (b t : List Char), noDelim b = true →
    b.getLast? ≠ some '-' → b.getLast? ≠ some '/' →
    pFin n (b ++ '-' :: '/' :: t) = pFin n ('-' :: '/' :: t)
  | _, [], _, _, _, _ => rfl
  | n, [c], t, _, h1, h2 => by
    have h1' : c ≠ '-' := fun e => h1 (by simp [e])
    have h2' : c ≠ '/' := fun e => h2 (by simp [e])
    simp only [List.cons_append, List.nil_append]
    exact pFin_other n c _ h1' h2'
  | n, c :: d :: b, t, hb, h1, h2 => by
    have hl1 : (d :: b).getLast? ≠ some '-' := by simpa [List.getLast?_cons_cons] using h1
    have hl2 : (d :: b).getLast? ≠ some '/' := by simpa [List.getLast?_cons_cons] using h2
    have hdb : noDelim (d :: b) = true := noDelim_tail hb
    simp only [List.cons_append]
    by_cases hc1 : c = '-'
    · subst hc1
      have hd : d ≠ '/' := by intro e; subst e; simp [noDelim] at hb
      rw [pFin_dash n d _ hd]
      exact pFin_flat n (d :: b) t hdb hl1 hl2
    · by_cases hc2 : c = '/'
      · subst hc2
        have hd : d ≠ '-' := by intro e; subst e; simp [noDelim] at hb
        rw [pFin_slash n d _ hd]
        exact pFin_flat n (d :: b) t hdb hl1 hl2
      · rw [pFin_other n c _ hc1 hc2]
        exact pFin_flat n (d :: b) t hdb hl1 hl2

/-- The block-comment step shared by both whitespace models: slash, hyphen, one character
stepped over (not a hyphen or `!`, which open doc comments), then the scanner at depth 1. -/
def comment (fin : Nat → List Char → Scan) :
    List Char → Option (Scan)
  | '/' :: '-' :: '-' :: _ => none
  | '/' :: '-' :: '!' :: _ => none
  | ['/', '-'] => some (.unterminated [])
  | '/' :: '-' :: _ :: r => some (fin 1 r)
  | _ => none

/-- A flat prologue: slash, hyphen, LF, a body with no adjacent hyphen-slash or
slash-hyphen that is empty or ends in LF, hyphen, slash. Both comment models end right
after it, at the same place. -/
theorem flat_prologue_closes_both (b t : List Char) (hb : noDelim b = true)
    (hl : b = [] ∨ b.getLast? = some '\n') :
    comment kFin ('/' :: '-' :: '\n' :: (b ++ '-' :: '/' :: t)) = some (.closed t) ∧
    comment pFin ('/' :: '-' :: '\n' :: (b ++ '-' :: '/' :: t)) = some (.closed t) := by
  have h1 : b.getLast? ≠ some '-' := by
    rcases hl with h | h
    · simp [h]
    · rw [h]; decide
  have h2 : b.getLast? ≠ some '/' := by
    rcases hl with h | h
    · simp [h]
    · rw [h]; decide
  refine ⟨?_, ?_⟩
  · show some (kFin 1 (b ++ '-' :: '/' :: t)) = some (.closed t)
    rw [kFin_flat 1 b t hb h1 h2]; rfl
  · show some (pFin 1 (b ++ '-' :: '/' :: t)) = some (.closed t)
    rw [pFin_flat 1 b t hb h1 h2]; rfl

/-- Without the last-character condition the conclusion fails: on body `x-` the elaborator
model closes after it; the Lake model steps over the closer's hyphen and runs off. -/
theorem flat_prologue_fails_on_trailing_hyphen :
    comment pFin "/-\nx--/\nZ".toList = some (.closed "\nZ".toList) ∧
    comment kFin "/-\nx--/\nZ".toList = some (.unterminated []) := by
  decide +kernel

/-! ### C2: one scanner does not serve both -/

/-- On x, two hyphens, slash, space, X (after an opener), the elaborator model closes and the
Lake model reports an unterminated comment. -/
theorem scanners_differ_on_dash_dash_slash :
    pFin 1 "x--/ X".toList = .closed " X".toList ∧ kFin 1 "x--/ X".toList = .unterminated [] := by
  decide +kernel

/-- Hyphen, hyphen, slash does not occur. -/
def noDashDashSlash : List Char → Bool
  | '-' :: '-' :: '/' :: _ => false
  | _ :: r => noDashDashSlash r
  | [] => true

theorem noDashDashSlash_tail {c : Char} {r : List Char} (h : noDashDashSlash (c :: r) = true) :
    noDashDashSlash r = true := by
  match c, r with
  | '-', '-' :: '/' :: _ => simp [noDashDashSlash] at h
  | c, [] => rfl
  | c, d :: r =>
    unfold noDashDashSlash at h
    split at h <;> first | exact h | simp_all

/-- Without hyphen, hyphen, slash, both scanner models end alike: both close at the same
place, or both report an unterminated comment (possibly at different positions). -/
theorem scanners_close_alike_without_dash_dash_slash : ∀ (n : Nat) (s : List Char),
    noDashDashSlash s = true → (kFin n s).rest? = (pFin n s).rest?
  | _, [], _ => rfl
  | n, c :: r, h => by
    by_cases h1 : c = '-'
    · subst h1
      cases r with
      | nil => rfl
      | cons d r =>
        by_cases hd : d = '/'
        · subst hd
          by_cases hn : n = 1
          · subst hn; rfl
          · have := scanners_close_alike_without_dash_dash_slash (n - 1) r
              (noDashDashSlash_tail (noDashDashSlash_tail h))
            simpa [kFin, pFin, hn] using this
        · rw [kFin_dash n d r hd, pFin_dash n d r hd]
          by_cases hd' : d = '-'
          · subst hd'
            cases r with
            | nil => rfl
            | cons e r =>
              have he : e ≠ '/' := by intro x; subst x; simp [noDashDashSlash] at h
              rw [pFin_dash n e r he]
              exact scanners_close_alike_without_dash_dash_slash n (e :: r)
                (noDashDashSlash_tail (noDashDashSlash_tail h))
          · rw [pFin_other n d r hd' hd]
            exact scanners_close_alike_without_dash_dash_slash n r
              (noDashDashSlash_tail (noDashDashSlash_tail h))
    · by_cases h2 : c = '/'
      · subst h2
        cases r with
        | nil => rfl
        | cons d r =>
          by_cases hd : d = '-'
          · subst hd
            have := scanners_close_alike_without_dash_dash_slash (n + 1) r
              (noDashDashSlash_tail (noDashDashSlash_tail h))
            simpa [kFin, pFin] using this
          · rw [kFin_slash n d r hd, pFin_slash n d r hd]
            exact scanners_close_alike_without_dash_dash_slash n (d :: r) (noDashDashSlash_tail h)
      · rw [kFin_other n c r h1 h2, pFin_other n c r h1 h2]
        exact scanners_close_alike_without_dash_dash_slash n r (noDashDashSlash_tail h)
termination_by _ s _ => s.length

/-- The condition is not necessary: on x, three hyphens, slash, space, X, which holds hyphen,
hyphen, slash, both models close at the same place. -/
theorem scanners_close_alike_on_three_dashes :
    kFin 1 "x---/ X".toList = .closed " X".toList ∧ pFin 1 "x---/ X".toList = .closed " X".toList := by
  decide +kernel

/-! ## 3. A model of Lake's header reader -/

/-- One import record: name components, `meta`, `all`, exported. -/
structure Imp where
  parts : List (List Char)
  isMeta : Bool
  importAll : Bool
  isExported : Bool
  deriving DecidableEq, Repr

/-- What a reader model reports: module bit, prelude bit, explicit imports in order. -/
structure Proj where
  isModule : Bool
  prelude : Bool
  imports : List Imp
  deriving DecidableEq, Repr

/-- A reader model's outcome. `outside`: the input leaves the fragment the model covers
(only the elaborator model returns it). `noFuel`: a fuel argument ran out. -/
inductive Out where
  | accept (h : Proj)
  | refuse
  | outside
  | noFuel
  deriving DecidableEq, Repr

/-- The result of a trivia scan: the next token's position, an error position, or no fuel. -/
inductive Step where
  | ok (rest : List Char)
  | err (pos : List Char)
  | noFuel
  deriving DecidableEq, Repr

/-- One step of trivia at a character `c` followed by `r`, shared by both whitespace models;
`fin` is the block-comment scanner and `crIsError` says whether a CR is an error.
`done`: a token starts here. `fail`: an error at the position. `cont`: trivia continues. -/
inductive WsAct where
  | done (rest : List Char)
  | fail (pos : List Char)
  | cont (rest : List Char)

def wsAct (fin : Nat → List Char → Scan) (crIsError : Bool) (c : Char) (r : List Char) : WsAct :=
  if c == '\t' || (crIsError && c == '\r') then .fail (c :: r)
  else if c == ' ' || c == '\n' || c == '\r' then .cont r
  else if c == '-' then
    if r.head? == some '-' then .cont ((r.drop 1).dropWhile (· != '\n')) else .done (c :: r)
  else if c == '/' then
    if r.head? == some '-' then
      match r.drop 1 with
      | [] => .fail []
      | d :: r' =>
        if d == '-' || d == '!' then .done (c :: r)
        else
          match fin 1 r' with
          | .closed r'' => .cont r''
          | .unterminated p => .fail p
    else .done (c :: r)
  else .done (c :: r)

/-- Model of Lake's `ParseImports.whitespace` (fuel-bounded): a tab is an error; space,
LF and CR are skipped; two hyphens start a line comment; slash, hyphen and a third
character other than a hyphen or `!` open a block comment scanned by `kFin`. -/
def kWs : Nat → List Char → Step
  | 0, _ => .noFuel
  | _ + 1, [] => .ok []
  | f + 1, c :: r =>
    match wsAct kFin false c r with
    | .done x => .ok x
    | .fail p => .err p
    | .cont x => kWs f x

/-- Model of `ParseImports.State`: the position is the remaining input, the error message a
flag. `prelude` and `exhausted` are ghost fields: the `prelude` decision, and fuel out. -/
structure KState where
  rest : List Char
  imports : List Imp := []
  badModifier : Bool := false
  err : Bool := false
  isModule : Bool := false
  isMeta : Bool := false
  isExported : Bool := false
  importAll : Bool := false
  prelude : Bool := false
  exhausted : Bool := false
  deriving Repr

/-- Trivia on a state; an error leaves the position at the error. -/
def kWsS (s : KState) : KState :=
  match kWs (s.rest.length + 1) s.rest with
  | .ok r => { s with rest := r }
  | .err p => { s with rest := p, err := true }
  | .noFuel => { s with err := true, exhausted := true }

/-- `keywordCore k failure success`: a literal prefix match, no boundary check. -/
def kKeyword (k : List Char) (failure success : KState → KState) (s : KState) : KState :=
  if k.isPrefixOf s.rest then success (kWsS { s with rest := s.rest.drop k.length })
  else failure s

/-- `andthen`. -/
def kThen (p q : KState → KState) (s : KState) : KState :=
  let s' := p s
  if s'.err then s' else q s'

def kSetIsModule (b : Bool) (s : KState) : KState := { s with isModule := b, isExported := !b }
def kSetMeta (s : KState) : KState :=
  if s.isModule then { s with isMeta := true } else { s with badModifier := true }
def kSetExported (s : KState) : KState :=
  if s.isModule then { s with isExported := true } else { s with badModifier := true }
def kSetImportAll (s : KState) : KState :=
  if s.isModule then { s with importAll := true } else { s with badModifier := true }

/-- The two records `main` pushes when `prelude` is absent. -/
def initPair : List Imp :=
  [⟨["Init".toList], false, false, true⟩, ⟨["Init".toList], true, false, true⟩]

/-- `isIdRestCold` and `isIdRestFast`, transcribed from `ParseImportsFast.lean`. -/
def kIdRestCold (c : Char) : Bool :=
  c = '_' || c = '\'' || c == '!' || c == '?' || leanLetterLike c || leanSubScriptAlnum c
def kIdRestFast (c : Char) : Bool :=
  c.isAlphanum || (c != '.' && c != '\n' && c != ' ' && kIdRestCold c)

/-- `isIdCont`: a dot followed by an identifier start or a left guillemet. -/
def isIdCont : List Char → Bool
  | '.' :: c :: _ => leanIdFirst c || c == '«'
  | _ => false

/-- `finalize` in `moduleIdent`: push the record, read trivia, reset the per-import flags. -/
def kFinalize (parts : List (List Char)) (s : KState) : KState :=
  let s := kWsS { s with imports := s.imports ++ [⟨parts, s.isMeta, s.importAll, s.isExported⟩] }
  { s with isMeta := false, importAll := false, isExported := !s.isModule }

/-- Model of `moduleIdent` (fuel-bounded). -/
def kIdent : Nat → List (List Char) → KState → KState
  | 0, _, s => { s with err := true, exhausted := true }
  | f + 1, parts, s =>
    match s.rest with
    | [] => { s with err := true }
    | c :: r =>
      if c == '«' then
        match r.dropWhile (· != '»') with
        | [] => { s with rest := [], err := true }
        | _ :: r2 =>
          let parts := parts ++ [r.takeWhile (· != '»')]
          if isIdCont r2 then kIdent f parts { s with rest := r2.drop 1 }
          else kFinalize parts { s with rest := r2 }
      else if leanIdFirst c then
        let parts := parts ++ [c :: r.takeWhile kIdRestFast]
        let r2 := r.dropWhile kIdRestFast
        if isIdCont r2 then kIdent f parts { s with rest := r2.drop 1 }
        else kFinalize parts { s with rest := r2 }
      else { s with err := true }

/-- `atomic`: on error, back to the starting position, error kept. -/
def kAtomic (p : KState → KState) (s : KState) : KState :=
  let s' := p s
  if s'.err then { s' with rest := s.rest } else s'

/-- `manyImports` (fuel-bounded): an error at the starting position is cleared and ends the
loop; an error after progress stays; a bad modifier on a success becomes an error there. -/
def kMany : Nat → (KState → KState) → KState → KState
  | 0, _, s => { s with err := true, exhausted := true }
  | f + 1, p, s =>
    let s' := p s
    if s'.err then
      if s'.rest.length == s.rest.length then { s' with err := false, badModifier := false }
      else s'
    else if s'.badModifier then { s' with rest := s.rest, badModifier := false, err := true }
    else kMany f p s'

/-- The atomic part of one directive: `public`?, `meta`?, `import`. -/
def kPrefix : KState → KState :=
  kAtomic (kThen (kKeyword "public".toList id kSetExported)
    (kThen (kKeyword "meta".toList id kSetMeta)
      (kKeyword "import".toList (fun s => { s with err := true }) id)))

/-- One directive: the atomic part, `all`?, the module name. -/
def kImport (f : Nat) : KState → KState :=
  kThen kPrefix (kThen (kKeyword "all".toList id kSetImportAll) (kIdent f []))

/-- `ParseImports.main`. -/
def kMain (f : Nat) : KState → KState :=
  kThen (kKeyword "module".toList (kSetIsModule false) (kSetIsModule true))
    (kThen (kKeyword "prelude".toList (fun s => { s with imports := s.imports ++ initPair })
      (fun s => { s with prelude := true }))
      (kMany f (kImport f)))

/-- The model of Lake's reader (`parseImports'`): leading trivia, then `main`; fuel is the
input length plus one. Without `prelude` the two pushed `Init` records are dropped from
the report and the prelude bit is false. -/
def kRead (input : List Char) : Out :=
  let s := kMain (input.length + 1) (kWsS { rest := input })
  if s.exhausted then .noFuel
  else if s.err then .refuse
  else .accept ⟨s.isModule, s.prelude, if s.prelude then s.imports else s.imports.drop 2⟩

theorem kIdRestFast_eq_leanIdRest (c : Char) : kIdRestFast c = leanIdRest c := by
  simp only [kIdRestFast, kIdRestCold, leanIdRest, leanLetterLike, leanSubScriptAlnum,
    Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, char_eq_iff,
    Char.toNat, UInt32.le_iff_toNat_le, ne_eq, UInt32.toNat_inj.symm]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, ne_eq,
    char_eq_iff, Char.toNat, UInt32.toNat_inj.symm]
  generalize c.val.toNat = n
  simp <;> omega

/-- A one-component, non-`meta`, non-`all` record. -/
def imp1 (name : String) (exported : Bool) (all : Bool := false) : Imp :=
  ⟨[name.toList], false, all, exported⟩


/-! ## 4. A model of the elaborator's header reader, on a fragment -/

/-- Model of `String.crlfToLf`, applied by `Parser.mkInputContext`: CR before LF is dropped. -/
def crlf : List Char → List Char
  | '\r' :: '\n' :: r => '\n' :: crlf r
  | c :: r => c :: crlf r
  | [] => []

/-- Model of the elaborator's `whitespace` (fuel-bounded): as `kWs`, but a CR is an error
and block comments are scanned by `pFin`. -/
def pWs : Nat → List Char → Step
  | 0, _ => .noFuel
  | _ + 1, [] => .ok []
  | f + 1, c :: r =>
    match wsAct pFin true c r with
    | .done x => .ok x
    | .fail p => .err p
    | .cont x => pWs f x

/-- The header parser's token table: 241 entries, as printed by the bundle adapter's
`--tables` run (see README). -/
def tokenTable : List String := [
  "!", "#check", "#check_assertions", "#check_failure", "#dump_async_env_state", "#eval",
  "#eval!", "#exit", "#import_path", "#print", "#show_deprecated_modules", "#synth",
  "#version", "#where", "#with_exporting", "$", "&", "(", ")", "*", "+", ",", ",*", "-", "->",
  ".", ".(", "..", ".{", "/-!", "/--", ":", "::", ":=", ";", ";*", "<", "<-", "<=", "<|",
  "=/=", "=>", "=?=", "?", "@", "@&", "@[", "Prop", "Sort", "StateRefT", "Type", "[", "]", "_",
  "`", "`(", "`(tactic|", "abbrev", "add_decl_doc", "all", "assert!", "assert_not_exists",
  "assert_not_imported", "attribute", "axiom", "binder_predicate", "binop%", "binop_lazy%",
  "binrel%", "binrel_no_prop%", "break", "builtin_initialize", "by", "catch", "class",
  "clear%", "coinductive", "coinductive_fixpoint", "continue", "dbg_trace", "debug_assert!",
  "decl_name%", "declare_syntax_cat", "decreasing_by", "def", "default_or_ofNonempty%",
  "deprecated_module", "deprecated_syntax", "deriving", "do", "docs_to_verso", "elab",
  "elabToSyntax%", "elab_rules", "else", "end", "ensure_expected_type%", "ensure_type_of%",
  "example", "export", "extends", "finally", "for", "for_in%", "for_in'%", "forall", "from",
  "fun", "gen_injective_theorems%", "grind_pattern", "have", "haveI", "hiding", "idbg", "if",
  "import", "in", "include", "inductive", "inductive_fixpoint", "inferInstanceAs", "infix",
  "infixl", "infixr", "init_grind_norm", "init_quot", "initialize", "instance",
  "leading_parser", "leftact%", "let", "letI", "let_delayed", "let_expr", "let_fun",
  "let_mvar%", "let_tmp", "let_λ", "local", "logNamedError", "logNamedErrorAt",
  "logNamedWarning", "logNamedWarningAt", "macro", "macro_rules", "match", "match_expr",
  "meta", "module", "mut", "mutual", "namespace", "no_error_if_unused%", "no_implicit_lambda%",
  "no_index", "nofun", "nomatch", "noncomputable", "nonrec", "notation", "omit", "opaque",
  "open", "panic!", "partial", "partial_fixpoint", "postfix", "prefix", "prelude", "private",
  "private_decl%", "protected", "public", "recommended_spelling", "register_error_explanation",
  "register_tactic_tag", "renaming", "repeat", "return", "rightact%", "scoped", "section",
  "sepBy(", "sepBy1(", "set_option", "show", "show_term_elab", "sorry", "struct_inst_default%",
  "structure", "suffices", "syntax", "tactic_alt", "tactic_extension", "tactic_name",
  "tactic_tag", "termination_by", "termination_by?", "then", "theorem", "throwNamedError",
  "throwNamedErrorAt", "trailing_parser", "try", "type_of%", "unicode(", "universe", "unless",
  "unlock_limits", "unop%", "unreachable!", "unsafe", "until", "value_of%", "variable",
  "wait_if_contains_mvar%", "wait_if_type_contains_mvar%", "wait_if_type_mvar%", "where",
  "while", "with", "with_decl_name%", "with_weak_namespace", "{", "|", "|*", "|>.", "}", "·",
  "λ", "←", "→", "↦", "∀", "⋯", "▸", "▸*", "⟨", "⟩", "⦃", "⦄"
]

/-- The table as character lists. -/
def tokenChars : List (List Char) := tokenTable.map String.toList

/-- The longest table entry that is a prefix of the input (`Trie.matchPrefix`). -/
def longestToken (s : List Char) : Option (List Char) :=
  tokenChars.foldl (fun best t =>
    if t.isPrefixOf s && (best.map List.length).getD 0 < t.length then some t else best) none

/-- UTF-8 length. -/
def utf8Len (l : List Char) : Nat := (l.map Char.utf8Size).sum

/-- Model of `rawStrLitFnAux` after the hashes and the opening quote, on `num` hashes:
`none` is the normal state, `some k` the closing state after `k` hashes. -/
def rawBody (num : Nat) : Option Nat → List Char → Option (List Char)
  | _, [] => none
  | none, '"' :: r => if num == 0 then some r else rawBody num (some 0) r
  | none, _ :: r => rawBody num none r
  | some k, '#' :: r => if k + 1 == num then some r else rawBody num (some (k + 1)) r
  | some _, '"' :: r => rawBody num (some 0) r
  | some _, _ :: r => rawBody num none r

/-- `isRawStrLitStart`, at the character after `r`. -/
def rawStart (r : List Char) : Bool := (r.dropWhile (· == '#')).head? == some '"'

/-- A raw string literal after its `r`: the rest after it, or `none` if unterminated. -/
def rawScan (r : List Char) : Option (List Char) :=
  let num := (r.takeWhile (· == '#')).length
  match r.drop num with
  | '"' :: body => rawBody num none body
  | _ => none

/-- The result of reading an identifier: components and the rest, an error position, or no
fuel. -/
inductive IRes where
  | ok (parts : List (List Char)) (rest : List Char)
  | err (pos : List Char)
  | noFuel

/-- Model of `identFnAux`'s loop (fuel-bounded), from a left guillemet or an identifier
start. -/
def pIdent : Nat → List (List Char) → List Char → IRes
  | 0, _, _ => .noFuel
  | _ + 1, _, [] => .err []
  | f + 1, parts, c :: r =>
    if c == '«' then
      match r.dropWhile (· != '»') with
      | [] => .err r
      | _ :: r2 =>
        let parts := parts ++ [r.takeWhile (· != '»')]
        if isIdCont r2 then pIdent f parts (r2.drop 1) else .ok parts r2
    else if leanIdFirst c then
      let parts := parts ++ [c :: r.takeWhile leanIdRest]
      let r2 := r.dropWhile leanIdRest
      if isIdCont r2 then pIdent f parts (r2.drop 1) else .ok parts r2
    else .err (c :: r)

/-- A token: a table atom, an identifier, or a raw string literal. -/
inductive Tok where
  | atom (t : List Char)
  | ident (parts : List (List Char))
  | raw
  deriving DecidableEq

/-- One token read. `tok t ws rest`: the token, whether trailing trivia was nonempty, the
position after the trivia. `err pos`: a lexical or trivia error at `pos`. `dollar`: a `$`
with no trailing trivia, directly followed by an identifier start, `«`, `(`, `$` or `[`,
where a parser with an antiquotation would try one whose success the model does not decide.
`literal`: the start of a string, character, numeric or name literal, whose lexing the
model does not cover. -/
inductive TRes where
  | eoi
  | tok (t : Tok) (ws : Bool) (rest : List Char)
  | err (pos : List Char)
  | dollar
  | literal
  | noFuel

/-- Trailing trivia after a token ending at `r`. -/
def pTrail (f : Nat) (t : Tok) (r : List Char) : TRes :=
  match pWs f r with
  | .ok r' => .tok t (decide (r'.length < r.length)) r'
  | .err p => .err p
  | .noFuel => .noFuel

/-- A character after `$` with which an antiquotation (`$x`, `$_`, `$(`, `$$`) or a splice
(`$[`) can continue. -/
def antiquotNext : List Char → Bool
  | d :: _ => leanIdFirst d || d == '«' || d == '(' || d == '$' || d == '['
  | [] => false

/-- Model of `tokenFn` at a position, on the fragment above. A `$` is lexed as the table
atom `$` with its trailing trivia; it is `dollar` only with no trivia and an `antiquotNext`
character after it, since every antiquotation and splice parser requires the `$` to be
followed directly (`checkNoWsBefore`) by such a character. -/
def pToken (f : Nat) : List Char → TRes
  | [] => .eoi
  | c :: r =>
    if c == '$' then
      match pTrail f (.atom ['$']) r with
      | .tok t false r' => if antiquotNext r' then .dollar else .tok t false r'
      | other => other
    else if c == '"' || (c == '\'' && r.head? != some '\'') || c.isDigit ||
        (c == '`' && (match r with | d :: _ => leanIdFirst d || d == '«' | [] => true)) then
      .literal
    else if c == 'r' && rawStart r then
      match rawScan r with
      | none => .err (c :: r)
      | some after => pTrail f .raw after
    else
      let tk := longestToken (c :: r)
      if c == '«' || leanIdFirst c then
        match pIdent f [] (c :: r) with
        | .err p => .err p
        | .noFuel => .noFuel
        | .ok parts after =>
          match tk with
          | some t =>
            if utf8Len ((c :: r).take ((c :: r).length - after.length)) ≤ utf8Len t then
              pTrail f (.atom t) ((c :: r).drop t.length)
            else pTrail f (.ident parts) after
          | none => pTrail f (.ident parts) after
      else
        match tk with
        | none => .err (c :: r)
        | some t => pTrail f (.atom t) ((c :: r).drop t.length)

/-- A parser's result: the position after it and whether its last token had trailing
trivia, a failure at a position, a `$` or a literal start as in `TRes`, or no fuel. -/
inductive PR where
  | ok (rest : List Char) (ws : Bool)
  | fail (pos : List Char)
  | dollar
  | literal
  | noFuel

/-- Model of a keyword symbol: a mismatch fails at the token's start. -/
def pSymbol (f : Nat) (k : String) (s : List Char) : PR :=
  match pToken f s with
  | .eoi => .fail s
  | .tok (.atom t) ws r => if t == k.toList then .ok r ws else .fail s
  | .tok _ _ _ => .fail s
  | .err p => .fail p
  | .dollar => .dollar
  | .literal => .literal
  | .noFuel => .noFuel

/-- The outcome of one `import` directive of the elaborator model. -/
inductive PStep where
  | stop
  | next (pub isMeta all : Bool) (parts : List (List Char)) (rest : List Char)
  | refuse
  | outside
  | noFuel

/-- Model of one `Module.import` inside `many`. The `atomic` prefix (`public`?, `meta`?,
`import`): any failure, and a literal start (never the keyword, whatever its lexing does),
ends the loop at the directive's start; a `dollar` token is `outside` (antiquotation or
splice). Then
`all`? and the identifier, where a failure after progress refuses, a literal start refuses
(it is not `all` and not an identifier), and a `dollar` token is `outside`. Then the partial trailing
dot: with no trivia after the identifier, the next token is read as the symbol `.` (no
antiquotation there, so a `$` is lexed as an atom: a trivia error after it refuses, else
the directive ends); a literal start is `outside`; a `.` followed by trivia refuses
(`checkNoWsBefore`); a `.` followed by a `dollar` token is `outside` (the identifier's
antiquotation); any other `.` refuses. -/
def pImport (f : Nat) (s : List Char) : PStep :=
  let opt (k : String) (s : List Char) (cont : Bool → List Char → PStep) : PStep :=
    match pSymbol f k s with
    | .ok r _ => cont true r
    | .fail p => if p.length == s.length then cont false s else .stop
    | .dollar => .outside
    | .literal => .stop
    | .noFuel => .noFuel
  opt "public" s fun pub s1 =>
  opt "meta" s1 fun isMeta s2 =>
  match pSymbol f "import" s2 with
  | .fail _ => .stop
  | .dollar => .outside
  | .literal => .stop
  | .noFuel => .noFuel
  | .ok s3 _ =>
    let afterAll (all : Bool) (s4 : List Char) : PStep :=
      match pToken f s4 with
      | .tok (.ident parts) ws r =>
        if ws then .next pub isMeta all parts r
        else
          match pToken f r with
          | .tok (.atom t) ws2 r2 =>
            if t == ['.'] then
              (if ws2 then .refuse
               else match pToken f r2 with
                 | .dollar => .outside
                 | .noFuel => .noFuel
                 | _ => .refuse)
            else .next pub isMeta all parts r
          | .err p => if p.length == r.length then .next pub isMeta all parts r else .refuse
          | .literal => .outside
          | .noFuel => .noFuel
          | _ => .next pub isMeta all parts r
      | .dollar => .outside
      | .noFuel => .noFuel
      | _ => .refuse
    match pSymbol f "all" s3 with
    | .ok s4 _ => afterAll true s4
    | .fail p => if p.length == s3.length then afterAll false s3 else .refuse
    | .dollar => .outside
    | .literal => .refuse
    | .noFuel => .noFuel

/-- A raw import directive of the elaborator model, before the post-checks. -/
structure PDir where
  pub : Bool
  isMeta : Bool
  all : Bool
  parts : List (List Char)

/-- The outcome of the directive loop. -/
inductive PLoop where
  | done (ds : List PDir)
  | refuse
  | outside
  | noFuel

/-- Model of `many Module.import` (fuel-bounded). -/
def pMany : Nat → List Char → List PDir → PLoop
  | 0, _, _ => .noFuel
  | f + 1, s, acc =>
    match pImport (f + 1) s with
    | .stop => .done acc
    | .next pub isMeta all parts r => pMany f r (acc ++ [⟨pub, isMeta, all, parts⟩])
    | .refuse => .refuse
    | .outside => .outside
    | .noFuel => .noFuel

/-- An optional leading keyword (`module`, `prelude`): absent on a failure at the start,
refused on a failure after progress; a `dollar` token (antiquotation or splice) or a
literal start (whose lexing decides between absent and refused) is `outside`. -/
def pLead (f : Nat) (k : String) (s : List Char) (cont : Bool → List Char → Out) : Out :=
  match pSymbol f k s with
  | .ok r _ => cont true r
  | .fail p => if p.length == s.length then cont false s else .refuse
  | .dollar => .outside
  | .literal => .outside
  | .noFuel => .noFuel

/-- `parseHeader`'s post-checks: a modifier without `module`, `all` with `public`. -/
def pChecks (isModule : Bool) (ds : List PDir) : Bool :=
  ds.all fun d => if isModule then !(d.all && d.pub) else !(d.pub || d.isMeta || d.all)

/-- The model of the elaborator's reader (`parseHeader`, error-free messages, explicit
imports), on inputs it covers; `outside` otherwise. -/
def pRead (input : List Char) : Out :=
  let s := crlf input
  let f := s.length + 1
  match pWs f s with
  | .err _ => .refuse
  | .noFuel => .noFuel
  | .ok s0 =>
    pLead f "module" s0 fun isModule s1 =>
    pLead f "prelude" s1 fun prelude s2 =>
    match pMany f s2 [] with
    | .refuse => .refuse
    | .outside => .outside
    | .noFuel => .noFuel
    | .done ds =>
      if pChecks isModule ds then
        .accept ⟨isModule, prelude,
          ds.map fun d => ⟨d.parts, d.isMeta, d.all, d.pub || !isModule⟩⟩
      else .refuse


/-! ## 5. R1: the Lake model's rollback -/

theorem kWsS_imports (s : KState) : (kWsS s).imports = s.imports := by
  unfold kWsS; split <;> rfl

/-- A state transformer that leaves the records alone. -/
def KeepsImports (p : KState → KState) : Prop := ∀ s, (p s).imports = s.imports

theorem kKeyword_keeps {k : List Char} {fl sc : KState → KState} (hf : KeepsImports fl)
    (hs : KeepsImports sc) : KeepsImports (kKeyword k fl sc) := by
  intro s; unfold kKeyword; split
  · rw [hs, kWsS_imports]
  · exact hf s

theorem kThen_keeps {p q : KState → KState} (hp : KeepsImports p) (hq : KeepsImports q) :
    KeepsImports (kThen p q) := by
  intro s; unfold kThen; dsimp only; split
  · exact hp s
  · rw [hq, hp]

theorem kAtomic_keeps {p : KState → KState} (hp : KeepsImports p) :
    KeepsImports (kAtomic p) := by
  intro s; unfold kAtomic; dsimp only; split
  · exact hp s
  · exact hp s

theorem kPrefix_imports (s : KState) : (kPrefix s).imports = s.imports := by
  have hid : KeepsImports id := fun _ => rfl
  have hex : KeepsImports kSetExported := by intro s; unfold kSetExported; split <;> rfl
  have hme : KeepsImports kSetMeta := by intro s; unfold kSetMeta; split <;> rfl
  have her : KeepsImports (fun s => { s with err := true }) := fun _ => rfl
  exact kAtomic_keeps (kThen_keeps (kKeyword_keeps hid hex)
    (kThen_keeps (kKeyword_keeps hid hme) (kKeyword_keeps her hid))) s

theorem kPrefix_rest_of_err (s : KState) (h : (kPrefix s).err = true) :
    (kPrefix s).rest = s.rest := by
  unfold kPrefix kAtomic at *
  dsimp only at *
  split at * <;> simp_all

/-- In the Lake model, an error in the atomic prefix of a directive (`public`?, `meta`?,
`import`, and the trivia after each) ends the directive loop without error, at the
directive's start, with the records read before it. -/
theorem lake_model_prefix_error_ends_loop (f g : Nat) (s : KState) (h : (kPrefix s).err = true) :
    (kMany (f + 1) (kImport g) s).err = false ∧ (kMany (f + 1) (kImport g) s).rest = s.rest ∧
    (kMany (f + 1) (kImport g) s).imports = s.imports := by
  have himp : kImport g s = kPrefix s := by
    simp [kImport, kThen, h]
  have hrest := kPrefix_rest_of_err s h
  simp only [kMany, himp, h, hrest, beq_self_eq_true, if_true]
  exact ⟨trivial, trivial, kPrefix_imports s⟩

/-- Witnesses: a tab or an unterminated comment after `import`. The Lake model reports no
import, the elaborator model refuses; after one import, both report it. -/
theorem lake_model_rollback_witnesses :
    kRead "import\tA".toList = .accept ⟨false, false, []⟩ ∧
    pRead "import\tA".toList = .refuse ∧
    kRead "import /- x".toList = .accept ⟨false, false, []⟩ ∧
    pRead "import /- x".toList = .refuse ∧
    kRead "import A\nimport\tB".toList = .accept ⟨false, false, [imp1 "A" true]⟩ ∧
    pRead "import A\nimport\tB".toList = .accept ⟨false, false, [imp1 "A" true]⟩ := by
  decide +kernel

/-- Witnesses: the Lake model ends the header at text that starts no directive and keeps
the name before it, or takes a keyword as a name; the elaborator model refuses. -/
theorem lake_model_accepts_three_inputs_elaborator_model_refuses :
    kRead "import A.".toList = .accept ⟨false, false, [imp1 "A" true]⟩ ∧
    pRead "import A.".toList = .refuse ∧
    kRead "import A.1".toList = .accept ⟨false, false, [imp1 "A" true]⟩ ∧
    pRead "import A.1".toList = .refuse ∧
    kRead "import def".toList = .accept ⟨false, false, [imp1 "def" true]⟩ ∧
    pRead "import def".toList = .refuse := by
  decide +kernel

/-! ## 6. R2: both models succeed with different reports -/

/-- Six inputs on which both models accept with different import lists. -/
theorem models_accept_six_inputs_with_different_imports :
    kRead "import /-x--/ A".toList = .accept ⟨false, false, []⟩ ∧
    pRead "import /-x--/ A".toList = .accept ⟨false, false, [imp1 "A" true]⟩ ∧
    kRead "module\nimport alloy".toList = .accept ⟨true, false, [imp1 "oy" false true]⟩ ∧
    pRead "module\nimport alloy".toList = .accept ⟨true, false, [imp1 "alloy" false]⟩ ∧
    kRead "/-x--/x-/ import A".toList = .accept ⟨false, false, [imp1 "A" true]⟩ ∧
    pRead "/-x--/x-/ import A".toList = .accept ⟨false, false, []⟩ ∧
    kRead "importFoo".toList = .accept ⟨false, false, [imp1 "Foo" true]⟩ ∧
    pRead "importFoo".toList = .accept ⟨false, false, []⟩ ∧
    kRead "module\nimport allA".toList = .accept ⟨true, false, [imp1 "A" false true]⟩ ∧
    pRead "module\nimport allA".toList = .accept ⟨true, false, [imp1 "allA" false]⟩ ∧
    kRead "module\npublicimport A".toList = .accept ⟨true, false, [imp1 "A" true]⟩ ∧
    pRead "module\npublicimport A".toList = .accept ⟨true, false, []⟩ := by
  decide +kernel

/-- So "where both models accept, their import lists are equal" is false. -/
theorem not_both_accept_implies_same_imports :
    ¬ ∀ s h₁ h₂, kRead s = .accept h₁ → pRead s = .accept h₂ → h₁.imports = h₂.imports := by
  intro hall
  have := hall "importFoo".toList _ _ (models_accept_six_inputs_with_different_imports.2.2.2.2.2.2.1)
    (models_accept_six_inputs_with_different_imports.2.2.2.2.2.2.2.1)
  exact absurd this (by decide)

/-- Equal import lists do not make equal reports: on `preludeX` the Lake model takes the
`prelude` prefix (no implicit `Init`), the elaborator model reads an identifier. -/
theorem models_differ_only_in_prelude_bit_on_preludeX :
    kRead "preludeX".toList = .accept ⟨false, true, []⟩ ∧
    pRead "preludeX".toList = .accept ⟨false, false, []⟩ := by
  decide +kernel

/-! ## 7. S1: soundness of a third reader against both models -/

/-- A third reader is sound against both models when every report it gives is the report
both models give. -/
def Sound (r : List Char → Option Proj) : Prop :=
  ∀ s h, r s = some h → kRead s = .accept h ∧ pRead s = .accept h

/-- The reader that reports where both models accept with equal reports, and refuses
elsewhere. -/
def bothAgree (s : List Char) : Option Proj :=
  match kRead s, pRead s with
  | .accept a, .accept b => if a = b then some a else none
  | _, _ => none

theorem bothAgree_sound : Sound bothAgree := by
  intro s h hr
  unfold bothAgree at hr
  split at hr
  · rename_i a b hk hp
    split at hr
    · rename_i hab
      cases hr; subst hab; exact ⟨hk, hp⟩
    · cases hr
  · cases hr

/-- A reader is sound iff each of its reports is also `bothAgree`'s. -/
theorem sound_iff_below_bothAgree (r : List Char → Option Proj) :
    Sound r ↔ ∀ s h, r s = some h → bothAgree s = some h := by
  constructor
  · intro hr s h hs
    obtain ⟨hk, hp⟩ := hr s h hs
    simp [bothAgree, hk, hp]
  · intro hb s h hs
    exact bothAgree_sound s h (hb s h hs)

/-- Refusing more keeps a sound reader sound, for any refusal predicate. -/
theorem sound_of_refusing_more (r : List Char → Option Proj) (bad : List Char → Bool)
    (hr : Sound r) : Sound (fun s => if bad s then none else r s) := by
  intro s h hs
  cases hb : bad s
  · simp only [hb] at hs; exact hr s h hs
  · simp [hb] at hs

/-- The reader that refuses everything is sound. -/
theorem refusing_everything_is_sound : Sound (fun _ => none) := by
  intro s h hs; cases hs

/-- The input holds a left guillemet or a dollar sign. -/
def holdsGuillemetOrDollar (s : List Char) : Bool := s.any fun c => c == '«' || c == '$'

/-- `bothAgree`, also refusing every input with a left guillemet or `$`, is sound. -/
theorem bothAgree_without_guillemet_or_dollar_is_sound :
    Sound (fun s => if holdsGuillemetOrDollar s then none else bothAgree s) :=
  sound_of_refusing_more _ _ bothAgree_sound

theorem bothAgree_none_of {s : List Char} {a b : Proj} (hk : kRead s = .accept a)
    (hp : pRead s = .accept b) (hab : a ≠ b) : bothAgree s = none := by
  unfold bothAgree; rw [hk, hp]; simp [hab]

/-- A sound reader refuses each input of `models_accept_six_inputs_with_different_imports`,
and `preludeX`. -/
theorem sound_reader_refuses_splits (r : List Char → Option Proj) (hr : Sound r) :
    r "import /-x--/ A".toList = none ∧ r "module\nimport alloy".toList = none ∧
    r "/-x--/x-/ import A".toList = none ∧ r "importFoo".toList = none ∧
    r "module\nimport allA".toList = none ∧ r "module\npublicimport A".toList = none ∧
    r "preludeX".toList = none := by
  have key : ∀ s, bothAgree s = none → r s = none := by
    intro s hs
    cases hrs : r s with
    | none => rfl
    | some h =>
      have := (sound_iff_below_bothAgree r).mp hr s h hrs
      rw [hs] at this; cases this
  obtain ⟨k1, p1, k2, p2, k3, p3, k4, p4, k5, p5, k6, p6⟩ := models_accept_six_inputs_with_different_imports
  obtain ⟨k7, p7⟩ := models_differ_only_in_prelude_bit_on_preludeX
  exact ⟨key _ (bothAgree_none_of k1 p1 (by decide +kernel)),
    key _ (bothAgree_none_of k2 p2 (by decide +kernel)),
    key _ (bothAgree_none_of k3 p3 (by decide +kernel)),
    key _ (bothAgree_none_of k4 p4 (by decide +kernel)),
    key _ (bothAgree_none_of k5 p5 (by decide +kernel)),
    key _ (bothAgree_none_of k6 p6 (by decide +kernel)),
    key _ (bothAgree_none_of k7 p7 (by decide +kernel))⟩

/-! ## 8. F1: the raw-string family -/

/-- `r`, `n` hashes, two quotes, `m` hashes, `x`, a quote, `l` hashes, a tab. -/
def famTail (n m l : Nat) : List Char :=
  List.replicate n '#' ++ ('"' :: '"' :: (List.replicate m '#' ++ ('x' :: '"' ::
    (List.replicate l '#' ++ ['\t']))))

def fam (n m l : Nat) : List Char := 'r' :: famTail n m l

/-- On text starting with `r` the Lake model reports no module, no prelude and no import:
no keyword starts with `r`. -/
theorem lake_model_reads_nothing_from_r_inputs (t : List Char) :
    kRead ('r' :: t) = .accept ⟨false, false, []⟩ := by
  simp [kRead, kMain, kWsS, kWs, wsAct, kKeyword, kThen, kMany, kImport, kPrefix, kAtomic,
    initPair, kSetIsModule, List.isPrefixOf]

theorem crlf_eq_self : ∀ l : List Char, (∀ c ∈ l, c ≠ '\r') → crlf l = l
  | [], _ => rfl
  | c :: r, h => by
    have hc : c ≠ '\r' := h c (by simp)
    have hr := crlf_eq_self r (fun d hd => h d (by simp [hd]))
    cases r with
    | nil => simp [crlf]
    | cons d r => simp [crlf, hc, hr]

theorem rawBody_hashes (num : Nat) (rest : List Char) :
    ∀ (j k : Nat), k < num → rawBody num (some k) (List.replicate j '#' ++ rest) =
      if num ≤ k + j then some (List.replicate (k + j - num) '#' ++ rest)
      else rawBody num (some (k + j)) rest
  | 0, k, hk => by simp [Nat.not_le.mpr hk]
  | j + 1, k, hk => by
    simp only [List.replicate_succ, List.cons_append]
    rw [rawBody]
    by_cases h1 : k + 1 = num
    · subst h1
      have h2 : k + 1 ≤ k + (j + 1) := by omega
      have h3 : k + (j + 1) - (k + 1) = j := by omega
      simp only [beq_self_eq_true, if_true, h2, h3]
    · have hk' : k + 1 < num := by omega
      have := rawBody_hashes num rest j (k + 1) hk'
      simp only [beq_iff_eq, h1, if_false, this]
      have e : k + 1 + j = k + (j + 1) := by omega
      rw [e]

theorem takeWhile_hashes (n : Nat) (rest : List Char) (h : rest.head? ≠ some '#') :
    (List.replicate n '#' ++ rest).takeWhile (· == '#') = List.replicate n '#' := by
  induction n with
  | zero =>
    cases rest with
    | nil => rfl
    | cons c r =>
      have : c ≠ '#' := fun e => h (by simp [e])
      simp [this]
  | succ n ih => simp [List.replicate_succ, ih]

theorem dropWhile_hashes (n : Nat) (rest : List Char) (h : rest.head? ≠ some '#') :
    (List.replicate n '#' ++ rest).dropWhile (· == '#') = rest := by
  induction n with
  | zero =>
    cases rest with
    | nil => rfl
    | cons c r =>
      have : c ≠ '#' := fun e => h (by simp [e])
      simp [this]
  | succ n ih => simp [List.replicate_succ, ih]

theorem rawBody_closing_other (num k : Nat) (c : Char) (r : List Char) (h1 : c ≠ '#')
    (h2 : c ≠ '"') : rawBody num (some k) (c :: r) = rawBody num none r := by
  rw [rawBody] <;> assumption

theorem rawBody_normal_quote (num : Nat) (r : List Char) :
    rawBody num none ('"' :: r) = if num == 0 then some r else rawBody num (some 0) r := by
  rw [rawBody]

/-- What the raw-string model returns on the family, after its `r`, for `1 ≤ n`. -/
theorem rawScan_famTail (n m l : Nat) (hn : 1 ≤ n) :
    rawScan (famTail n m l) =
    if n ≤ m then some (List.replicate (m - n) '#' ++ ('x' :: '"' :: (List.replicate l '#' ++ ['\t'])))
    else if n ≤ l then some (List.replicate (l - n) '#' ++ ['\t'])
    else none := by
  unfold rawScan famTail
  rw [takeWhile_hashes n _ (by simp), List.length_replicate]
  dsimp only
  rw [List.drop_left' List.length_replicate]
  show rawBody n none ('"' :: (List.replicate m '#' ++ ('x' :: '"' ::
    (List.replicate l '#' ++ ['\t'])))) = _
  rw [rawBody]
  have hn0 : (n == 0) = false := by simp; omega
  simp only [hn0, Bool.false_eq_true, if_false]
  rw [rawBody_hashes n _ m 0 (by omega)]
  simp only [Nat.zero_add]
  by_cases hm : n ≤ m
  · simp [hm]
  · simp only [hm, if_false]
    rw [rawBody_closing_other n m 'x' _ (by decide) (by decide), rawBody_normal_quote]
    simp only [hn0, Bool.false_eq_true, if_false]
    rw [rawBody_hashes n _ l 0 (by omega)]
    simp only [Nat.zero_add]
    by_cases hl : n ≤ l
    · simp [hl]
    · simp only [hl, if_false]
      rw [rawBody_closing_other n l '\t' _ (by decide) (by decide), rawBody]

theorem pWs_plain (g : Nat) (c : Char) (t : List Char) (h1 : c ≠ '\t') (h2 : c ≠ '\r')
    (h3 : c ≠ ' ') (h4 : c ≠ '\n') (h5 : c ≠ '-') (h6 : c ≠ '/') :
    pWs (g + 1) (c :: t) = .ok (c :: t) := by
  simp [pWs, wsAct, h1, h2, h3, h4, h5, h6]

theorem pWs_tab (g : Nat) : pWs (g + 1) ['\t'] = .err ['\t'] := by
  simp [pWs, wsAct]

/-- If the first token of the elaborator model is a raw string literal, or fails at its
start, the model reports an empty header. -/
theorem pRead_first_token_inert (s : List Char) (hc : crlf s = s)
    (hw : pWs (s.length + 1) s = .ok s)
    (hT : pToken (s.length + 1) s = .err s ∨ ∃ w r, pToken (s.length + 1) s = .tok .raw w r) :
    pRead s = .accept ⟨false, false, []⟩ := by
  rcases hT with hT | ⟨w, r, hT⟩
  · simp [pRead, hc, hw, pLead, pSymbol, hT, pMany, pImport, pChecks]
  · simp [pRead, hc, hw, pLead, pSymbol, hT, pMany, pImport, pChecks]

/-- If the first token's trivia of the elaborator model fails after progress, the model
refuses. -/
theorem pRead_first_token_error (s p : List Char) (hc : crlf s = s)
    (hw : pWs (s.length + 1) s = .ok s) (hT : pToken (s.length + 1) s = .err p)
    (hp : p.length ≠ s.length) : pRead s = .refuse := by
  simp [pRead, hc, hw, pLead, pSymbol, hT, hp]

theorem crlf_eq_self_of_all (l : List Char) (h : l.all (· != '\r') = true) : crlf l = l :=
  crlf_eq_self l (by simpa using h)

theorem pToken_fam (f n m l : Nat) :
    pToken f (fam n m l) =
      match rawScan (famTail n m l) with
      | none => .err (fam n m l)
      | some after => pTrail f .raw after := by
  have hs : rawStart (famTail n m l) = true := by
    unfold rawStart famTail
    rw [dropWhile_hashes n _ (by simp)]
    rfl
  simp only [fam, pToken, hs]
  rfl

/-- F1, for all `n ≥ 1`, `m`, `l`: the elaborator model refuses `fam n m l` iff `m < n`
and `l = n`, and otherwise reports an empty header; the Lake model reports an empty
header. -/
theorem fam_refused_by_elaborator_model_iff (n m l : Nat) (hn : 1 ≤ n) :
    pRead (fam n m l) =
      (if m < n ∧ l = n then .refuse else .accept ⟨false, false, []⟩) ∧
    kRead (fam n m l) = .accept ⟨false, false, []⟩ := by
  refine ⟨?_, lake_model_reads_nothing_from_r_inputs _⟩
  have hc : crlf (fam n m l) = fam n m l := by
    apply crlf_eq_self_of_all
    simp [fam, famTail, List.all_append]
  have hw : pWs ((fam n m l).length + 1) (fam n m l) = .ok (fam n m l) := by
    simp only [fam]
    exact pWs_plain _ 'r' _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hT := pToken_fam ((fam n m l).length + 1) n m l
  rw [rawScan_famTail n m l hn] at hT
  by_cases hm : n ≤ m
  · simp only [hm, if_true] at hT
    have hnot : ¬ (m < n ∧ l = n) := by omega
    simp only [hnot, if_false]
    apply pRead_first_token_inert _ hc hw
    right
    refine ⟨false, List.replicate (m - n) '#' ++ ('x' :: '"' :: (List.replicate l '#' ++ ['\t'])), ?_⟩
    rw [hT]
    unfold pTrail
    cases hk : m - n with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      rw [pWs_plain _ 'x' _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      simp
    | succ k =>
      simp only [List.replicate_succ, List.cons_append]
      rw [pWs_plain _ '#' _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
      simp
  · simp only [hm, if_false] at hT
    by_cases hl : n ≤ l
    · simp only [hl, if_true] at hT
      by_cases he : l = n
      · subst he
        have hyes : m < l ∧ l = l := ⟨by omega, rfl⟩
        simp only [hyes, and_self, if_true]
        simp only [Nat.sub_self, List.replicate_zero, List.nil_append] at hT
        unfold pTrail at hT
        rw [pWs_tab] at hT
        apply pRead_first_token_error _ ['\t'] hc hw hT
        simp [fam, famTail]
      · have hnot : ¬ (m < n ∧ l = n) := by omega
        simp only [hnot, if_false]
        apply pRead_first_token_inert _ hc hw
        right
        refine ⟨false, List.replicate (l - n) '#' ++ ['\t'], ?_⟩
        rw [hT]
        unfold pTrail
        obtain ⟨k, hk⟩ : ∃ k, l - n = k + 1 := ⟨l - n - 1, by omega⟩
        rw [hk]
        simp only [List.replicate_succ, List.cons_append]
        rw [pWs_plain _ '#' _ (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)]
        simp
    · simp only [hl, if_false] at hT
      have hnot : ¬ (m < n ∧ l = n) := by omega
      simp only [hnot, if_false]
      exact pRead_first_token_inert _ hc hw (Or.inl hT)

/-! ## Axiom report -/

#print axioms leanLetterLike_is_core
#print axioms leanSubScriptAlnum_is_core
#print axioms leanIdFirst_is_core
#print axioms leanIdRest_is_core
#print axioms rustIdFirst_eq_leanIdFirst
#print axioms rustIdRestFixed_eq_leanIdRest
#print axioms rustIdRestOld_eq_widened
#print axioms rustIdRestOld_ne_iff
#print axioms rustIdRestOld_admits_208a
#print axioms agreeing_alphabet_cannot_distinguish
#print axioms map_is_local
#print axioms fuzz_alphabet_in_agreement_set
#print axioms kFin_flat
#print axioms pFin_flat
#print axioms flat_prologue_closes_both
#print axioms flat_prologue_fails_on_trailing_hyphen
#print axioms scanners_differ_on_dash_dash_slash
#print axioms scanners_close_alike_without_dash_dash_slash
#print axioms scanners_close_alike_on_three_dashes
#print axioms kIdRestFast_eq_leanIdRest
#print axioms lake_model_prefix_error_ends_loop
#print axioms lake_model_rollback_witnesses
#print axioms lake_model_accepts_three_inputs_elaborator_model_refuses
#print axioms models_accept_six_inputs_with_different_imports
#print axioms not_both_accept_implies_same_imports
#print axioms models_differ_only_in_prelude_bit_on_preludeX
#print axioms bothAgree_sound
#print axioms sound_iff_below_bothAgree
#print axioms sound_of_refusing_more
#print axioms refusing_everything_is_sound
#print axioms bothAgree_without_guillemet_or_dollar_is_sound
#print axioms sound_reader_refuses_splits
#print axioms lake_model_reads_nothing_from_r_inputs
#print axioms rawScan_famTail
#print axioms fam_refused_by_elaborator_model_iff

end HeaderReaders
