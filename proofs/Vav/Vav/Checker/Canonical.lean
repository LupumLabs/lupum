import Vav.EncodingContract
import Vav.Checker.Indexed

/-! Canonical serialization supplies the spelling premises of checker completeness. -/

namespace Vav.Checker

open Aeneas Aeneas.Std Result vav_core Indexed

private theorem segment_span (accept : U8 → Prop) (before segment after : List U8)
    (accepted : ∀ byte ∈ segment, accept byte) :
    ByteSpan accept (before ++ segment ++ after) before.length
      (before.length + segment.length) := by
  refine ⟨by omega, by simp, ?_⟩
  intro index lower upper
  simp only [List.append_assoc]
  rw [List.getElem_append_right lower,
    List.getElem_append_left («as» := segment) (bs := after) (by omega)]
  exact accepted _ (List.getElem_mem _)

private theorem segment_run (accept : U8 → Prop) (before segment after : List U8)
    (accepted : ∀ byte ∈ segment, accept byte)
    (stopped : ∀ byte, after.head? = some byte → ¬ accept byte) :
    MaximalRun accept (before ++ segment ++ after) before.length
      (before.length + segment.length) := by
  refine ⟨segment_span accept before segment after accepted, ?_⟩
  intro bound
  cases after with
  | nil => simp only [List.append_nil, List.length_append] at bound; omega
  | cons byte rest =>
      have boundary : before.length + segment.length = (before ++ segment).length := by simp
      simp only [boundary, List.getElem_append_right («as» := before ++ segment)
        (bs := byte :: rest) (i := (before ++ segment).length) le_rfl, Nat.sub_self,
        List.getElem_cons_zero]
      exact stopped byte rfl

private theorem segment_text (before token after : List U8) :
    (before ++ token ++ after).slice before.length (before.length + token.length) = token := by
  simp [List.slice, List.append_assoc]

private theorem lowercase_not_whitespace {byte : U8} (lowercase : IsLowercase byte) :
    ¬ IsWhitespace byte := by
  simp only [IsLowercase, IsWhitespace] at *
  scalar_tac

private theorem lexes_segment (before padding token after : List U8)
    (whitespace : ∀ byte ∈ padding, IsWhitespace byte) (nonempty : token ≠ [])
    (shape : token = [40#u8] ∨ token = [41#u8] ∨
      ((∀ byte ∈ token, IsLowercase byte) ∧
        (∀ byte, after.head? = some byte → ¬ IsLowercase byte)))
    (separated : Separated (before ++ padding ++ token ++ after) before.length
      (before.length + padding.length) token) :
    Lexes (before ++ padding ++ token ++ after) before.length token
      (before.length + padding.length + token.length) := by
  have nonspace : ∀ byte ∈ token, ¬ IsWhitespace byte := by
    rcases shape with rfl | rfl | ⟨lowercase, _⟩
    · simp only [List.mem_singleton]; rintro byte rfl; simp [IsWhitespace]
    · simp only [List.mem_singleton]; rintro byte rfl; simp [IsWhitespace]
    · exact fun byte member => lowercase_not_whitespace (lowercase byte member)
  have stopped : ∀ byte, (token ++ after).head? = some byte → ¬ IsWhitespace byte := by
    cases token with
    | nil => exact (nonempty rfl).elim
    | cons first rest =>
        intro byte firstByte
        have same : first = byte := by simpa using firstByte
        subst byte
        exact nonspace first (by simp)
  refine ⟨before.length + padding.length, ?_, separated, ?_⟩
  · simpa only [List.append_assoc] using segment_run IsWhitespace before padding
      (token ++ after) whitespace stopped
  · refine ⟨by have := List.length_pos_iff.mpr nonempty; omega, by simp; omega, ?_, ?_⟩
    · simpa only [List.length_append] using segment_text (before ++ padding) token after
    · rcases shape with rfl | rfl | ⟨lowercase, stopped⟩
      · left
        refine ⟨rfl, Or.inl ?_⟩
        simpa only [List.length_append, List.append_assoc, List.singleton_append] using
          (show ((before ++ padding) ++ 40#u8 :: after)[(before ++ padding).length]? =
            some 40#u8 by simp)
      · left
        refine ⟨rfl, Or.inr ?_⟩
        simpa only [List.length_append, List.append_assoc, List.singleton_append] using
          (show ((before ++ padding) ++ 41#u8 :: after)[(before ++ padding).length]? =
            some 41#u8 by simp)
      · right
        simpa only [List.length_append] using
          segment_run IsLowercase (before ++ padding) token after lowercase stopped

private theorem open_spaced (before after : List U8) :
    Lexes (before ++ [32#u8, 40#u8] ++ after) before.length [40#u8] (before.length + 2) := by
  simpa only [List.length_cons, List.length_nil, List.append_assoc, List.singleton_append,
    Nat.add_assoc] using lexes_segment before [32#u8] [40#u8] after
      (by simp [IsWhitespace]) (by simp) (Or.inl rfl) (Or.inl (by simp))

private theorem close_spells (before after : List U8) :
    Lexes (before ++ 41#u8 :: after) before.length [41#u8] (before.length + 1) := by
  simpa only [List.length_nil, List.length_cons, List.append_nil, Nat.add_zero,
    List.singleton_append, List.append_assoc, Nat.zero_add] using lexes_segment before [] [41#u8] after
      (by simp) (by simp) (Or.inr (Or.inl rfl)) (by simp [Separated])

private theorem word_spaced (before word after : List U8) (nonempty : word ≠ [])
    (lowercase : ∀ byte ∈ word, IsLowercase byte)
    (stopped : ∀ byte, after.head? = some byte → ¬ IsLowercase byte) :
    Lexes (before ++ 32#u8 :: word ++ after) before.length word
      (before.length + 1 + word.length) := by
  simpa only [List.length_cons, List.length_nil, List.append_assoc, List.singleton_append] using
    lexes_segment before [32#u8] word after (by simp [IsWhitespace]) nonempty
      (Or.inr (Or.inr ⟨lowercase, stopped⟩)) (Or.inl (by simp))

private theorem word_after_open (before word after : List U8) (nonempty : word ≠ [])
    (lowercase : ∀ byte ∈ word, IsLowercase byte)
    (stopped : ∀ byte, after.head? = some byte → ¬ IsLowercase byte) :
    Lexes (before ++ 40#u8 :: word ++ after) (before.length + 1) word
      (before.length + 1 + word.length) := by
  simpa only [List.length_cons, List.length_nil, List.length_append, List.append_nil,
    Nat.add_zero, List.append_assoc, List.singleton_append] using
    lexes_segment (before ++ [40#u8]) [] word after (by simp) nonempty
      (Or.inr (Or.inr ⟨lowercase, stopped⟩)) (by
        simp [Separated, List.append_assoc])

private theorem index_spaced (before after : List U8) (count : Nat)
    (stopped : ∀ byte, after.head? = some byte → ¬ IsLowercase byte) :
    IndexSpells (before ++ 32#u8 :: indexBytes count ++ after) before.length count
      (before.length + 1 + (indexBytes count).length) := by
  induction count generalizing before after with
  | zero =>
      refine ⟨before.length, before.length + 6, rfl, ?_, rfl⟩
      exact word_spaced before _ after (by simp [indexBytes])
        (by simp [indexBytes, IsLowercase]) stopped
  | succ count ih =>
      let beforeIndex := before ++ [32#u8, 40#u8, 102#u8, 115#u8, 117#u8, 99#u8]
      obtain ⟨afterPrefix, afterZero, prefixes, zero, suffix⟩ :=
        ih beforeIndex (41#u8 :: after) (by simp [IsLowercase])
      refine ⟨afterPrefix, afterZero, ⟨before.length + 2, before.length + 6, ?_, ?_, ?_⟩,
        ?_, ?_⟩
      · simpa [indexBytes, List.append_assoc] using
          open_spaced before ([102#u8, 115#u8, 117#u8, 99#u8, 32#u8] ++ indexBytes count ++
            41#u8 :: after)
      · simpa [indexBytes, List.append_assoc, Nat.add_assoc] using
          word_after_open (before ++ [32#u8]) [102#u8, 115#u8, 117#u8, 99#u8]
            (32#u8 :: indexBytes count ++ 41#u8 :: after) (by simp)
            (by simp [IsLowercase]) (by simp [IsLowercase])
      · simpa [beforeIndex, indexBytes, List.append_assoc] using prefixes
      · simpa [beforeIndex, indexBytes, List.append_assoc] using zero
      · apply IndexSuffix.snoc
          (by simpa [beforeIndex, indexBytes, List.append_assoc] using suffix)
        convert close_spells (beforeIndex ++ 32#u8 :: indexBytes count) after using 1 <;>
          simp [beforeIndex, indexBytes, List.append_assoc, Nat.add_assoc] <;> omega

private theorem literal_canonical (before after : List U8) (start : Nat) (value : Bool)
    (opened : Lexes (before ++ literalBytes value ++ after) start [40#u8] (before.length + 1)) :
    LiteralSpells (before ++ literalBytes value ++ after) start value
      (before.length + (literalBytes value).length) := by
  let word := if value then [116#u8, 114#u8, 117#u8, 101#u8]
    else [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]
  refine ⟨before.length + 1, before.length + 4, before.length + 5 + word.length,
    opened, ?_, ?_, ?_⟩
  · simpa [literalBytes, word, List.append_assoc, Nat.add_assoc] using
      word_after_open before [108#u8, 105#u8, 116#u8] (32#u8 :: word ++ 41#u8 :: after)
        (by simp) (by simp [IsLowercase]) (by simp [IsLowercase])
  · simpa [literalBytes, word, List.append_assoc, Nat.add_assoc] using
      word_spaced (before ++ [40#u8, 108#u8, 105#u8, 116#u8]) word (41#u8 :: after)
        (by cases value <;> simp [word])
        (by cases value <;> simp [word, IsLowercase]) (by simp [IsLowercase])
  · convert close_spells (before ++ [40#u8, 108#u8, 105#u8, 116#u8, 32#u8] ++ word) after
      using 1 <;> cases value <;> simp [literalBytes, word, List.append_assoc, Nat.add_assoc]

private theorem parameter_canonical (before after : List U8) (start count : Nat)
    (opened : Lexes
      (before ++ [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8] ++ indexBytes count ++
        41#u8 :: after) start [40#u8] (before.length + 1)) :
    ParameterSpells
      (before ++ [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8] ++ indexBytes count ++
        41#u8 :: after) start count (before.length + 8 + (indexBytes count).length) := by
  refine ⟨before.length + 1, before.length + 6, before.length + 7 + (indexBytes count).length,
    opened, ?_, ?_, ?_⟩
  · simpa [List.append_assoc, Nat.add_assoc] using
      word_after_open before [112#u8, 97#u8, 114#u8, 97#u8, 109#u8]
        (32#u8 :: indexBytes count ++ 41#u8 :: after) (by simp)
        (by simp [IsLowercase]) (by simp [IsLowercase])
  · simpa [List.append_assoc, Nat.add_assoc] using
      index_spaced (before ++ [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8])
        (41#u8 :: after) count (by simp [IsLowercase])
  · convert close_spells
      (before ++ [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8] ++ indexBytes count)
      after using 1 <;> simp [List.append_assoc, Nat.add_assoc] <;> omega

private theorem canonical_opens (lowered : core.Term) :
    ∃ tail, targetCanonicalBytes lowered = 40#u8 :: tail := by
  cases lowered <;> exact ⟨_, rfl⟩

private theorem open_canonical_spaced (before after : List U8) (lowered : core.Term) :
    Lexes (before ++ 32#u8 :: targetCanonicalBytes lowered ++ after) before.length [40#u8]
      (before.length + 2) := by
  obtain ⟨tail, canonical⟩ := canonical_opens lowered
  rw [canonical]
  simpa [List.append_assoc] using open_spaced before (tail ++ after)

private theorem canonical_with_open (lowered : core.Term) (before after : List U8) (start : Nat)
    (opened : Lexes (before ++ targetCanonicalBytes lowered ++ after) start [40#u8]
      (before.length + 1)) :
    TermSpells (before ++ targetCanonicalBytes lowered ++ after) start lowered
      (before.length + (targetCanonicalBytes lowered).length) := by
  induction lowered generalizing before after start with
  | Literal value => exact literal_canonical before after start value opened
  | Parameter index =>
      have spelling := parameter_canonical before after start index.val
        (by simpa [targetCanonicalBytes, List.append_assoc] using opened)
      convert spelling using 1 <;>
        simp [TermSpells, targetCanonicalBytes, List.append_assoc, Nat.add_assoc]
      omega
  | Choose condition yes no ihc ihy ihn =>
      let beforeCondition := before ++ [40#u8, 98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8, 32#u8]
      let beforeYes := beforeCondition ++ targetCanonicalBytes condition ++ [32#u8]
      let beforeNo := beforeYes ++ targetCanonicalBytes yes ++ [32#u8]
      have conditionSpells := ihc beforeCondition
        (32#u8 :: targetCanonicalBytes yes ++ 32#u8 :: targetCanonicalBytes no ++ 41#u8 :: after)
        (before.length + 7) (by
          simpa [beforeCondition, List.append_assoc, Nat.add_assoc] using
            open_canonical_spaced
              (before ++ [40#u8, 98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8])
              (32#u8 :: targetCanonicalBytes yes ++ 32#u8 :: targetCanonicalBytes no ++
                41#u8 :: after) condition)
      have yesSpells := ihy beforeYes
        (32#u8 :: targetCanonicalBytes no ++ 41#u8 :: after)
        (beforeCondition.length + (targetCanonicalBytes condition).length) (by
          simpa [beforeYes, List.append_assoc, Nat.add_assoc] using
            open_canonical_spaced (beforeCondition ++ targetCanonicalBytes condition)
              (32#u8 :: targetCanonicalBytes no ++ 41#u8 :: after) yes)
      have noSpells := ihn beforeNo (41#u8 :: after)
        (beforeYes.length + (targetCanonicalBytes yes).length) (by
          simpa [beforeNo, List.append_assoc, Nat.add_assoc] using
            open_canonical_spaced (beforeYes ++ targetCanonicalBytes yes) (41#u8 :: after) no)
      refine ⟨before.length + 1, before.length + 7,
        beforeCondition.length + (targetCanonicalBytes condition).length,
        beforeYes.length + (targetCanonicalBytes yes).length,
        beforeNo.length + (targetCanonicalBytes no).length, opened, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [targetCanonicalBytes, List.append_assoc, Nat.add_assoc] using
          word_after_open before [98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8]
            (32#u8 :: targetCanonicalBytes condition ++ 32#u8 :: targetCanonicalBytes yes ++
              32#u8 :: targetCanonicalBytes no ++ 41#u8 :: after) (by simp)
            (by simp [IsLowercase]) (by simp [IsLowercase])
      · simpa [beforeCondition, targetCanonicalBytes, List.append_assoc] using conditionSpells
      · simpa [beforeCondition, beforeYes, targetCanonicalBytes, List.append_assoc] using yesSpells
      · simpa [beforeCondition, beforeYes, beforeNo, targetCanonicalBytes, List.append_assoc] using noSpells
      · convert close_spells (beforeNo ++ targetCanonicalBytes no) after using 1 <;>
          simp [beforeCondition, beforeYes, beforeNo, targetCanonicalBytes, List.append_assoc,
            Nat.add_assoc]
        omega

/-- Canonical bytes satisfy the same grammar used by the actual checker. -/
theorem canonical_spells (lowered : core.Term) :
    TermSpells (targetCanonicalBytes lowered) 0 lowered (targetCanonicalBytes lowered).length := by
  have opened : Lexes (targetCanonicalBytes lowered) 0 [40#u8] 1 := by
    obtain ⟨tail, canonical⟩ := canonical_opens lowered
    rw [canonical]
    simpa using lexes_segment [] [] [40#u8] tail (by simp) (by simp)
      (Or.inl rfl) (by simp [Separated])
  simpa using canonical_with_open lowered [] [] 0 (by simpa using opened)

theorem whitespace_at_end (bytes : List U8) :
    MaximalRun IsWhitespace bytes bytes.length bytes.length := by
  exact ⟨⟨le_rfl, le_rfl, by omega⟩, by omega⟩

/-- Byte validation checks agreement with the supplied target, not source-scope admission. -/
theorem validate_canonical (lowered : core.Term) (scope : Usize) (bytes : Slice U8)
    (canonical : bytes.val = targetCanonicalBytes lowered) (budget : bytes.length ≤ 262144) :
    check.validate lowered scope scope bytes = ok (.Ok ()) := by
  apply (validate_term_iff lowered scope scope bytes).mpr
  refine ⟨by scalar_tac, rfl, bytes.length, ?_, whitespace_at_end bytes.val⟩
  simpa only [Slice.length, canonical] using canonical_spells lowered

end Vav.Checker

/-- info: 'Vav.Checker.canonical_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.canonical_spells

/-- info: 'Vav.Checker.whitespace_at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_at_end

/-- info: 'Vav.Checker.validate_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_canonical
