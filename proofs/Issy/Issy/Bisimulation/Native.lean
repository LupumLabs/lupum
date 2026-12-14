/- Contract-relative proofs for the extracted spoiler checker (S833 intake).

   `MinervaOrder.Spine` proves that apartness, one challenge with every reply, is exactly
   non-bisimilarity. `Issy.Bisimulation.Certificate` proves that a spoiler graph, a list
   of records each citing earlier records for every reply, is sound: a valid graph proves
   its root apart at the root's claimed depth, with no finiteness assumption. This module
   states what the generated checker decides. Two lists of step relations, one per label,
   denote a labelled transition system on machine words; the generated `check_parts`
   never fails; and whenever it answers `Apart d`, the graph its inputs denote is valid
   for the two denoted systems, so the root pair is apart at rank `d` and not bisimilar.
   Acceptance also recovers the strong wire conditions for every input record, including
   uniqueness of state pairs and replies and equality of the stored and computed depths.
   No well-formedness of the inputs is assumed: every fact the soundness proof uses is a
   check the code performs. The claims are relative to translation adequacy only: no
   collection model and no external function enters this slice. -/
import Issy.Bisimulation.Funs
import FixedBitRows
import Issy.Bisimulation.Certificate

open Aeneas Aeneas.Std Result ControlFlow Error WP
open MinervaOrder.Spine

namespace Issy.Bisimulation.Native

abbrev Rel := issy.bisimulation.Steps
abbrev Chal := issy.bisimulation.Challenge

/-! ## Denotation -/

/-- Row `x` of a relation: the targets' word for source `x`, zero out of range. -/
def row (R : Rel) (x : ℕ) : Std.U64 := FixedBitRows.arow R.rows x

/-- The machine system of a list of relations, one per label: label `a` steps `x` to `y`
exactly when bit `y` of row `x` of relation `a` is set. -/
def machine (sys : List Rel) : LTS ℕ ℕ :=
  ⟨fun x a y => ∃ h : a < sys.length, (row sys[a] x).val.testBit y = true⟩

/-- The state of an answering record on the mover's side: it must be the challenged
target. -/
def key (c answer : Chal) : Std.Usize := if c.from_left then answer.left else answer.right

/-- The state of an answering record on the other side: the reply it answers. -/
def reply (c answer : Chal) : Std.Usize := if c.from_left then answer.right else answer.left

/-- The reply window of a record: the indices it cites, in order. -/
def window (replies : List Std.Usize) (c : Chal) : List ℕ :=
  ((replies.drop c.replies_start.val).take c.replies_len.val).map (·.val)

/-- The record a challenge denotes. -/
def toRecord (replies : List Std.Usize) (c : Chal) : Record ℕ ℕ ℕ :=
  ⟨c.left.val, c.right.val,
    if c.from_left then .left c.label.val c.target.val else .right c.label.val c.target.val,
    window replies c, c.depth.val⟩

/-- The spoiler graph the checker's inputs denote. -/
def toGraph (challenges : List Chal) (replies : List Std.Usize) (root : Std.Usize) :
    SpoilerGraph ℕ ℕ ℕ :=
  ⟨challenges.map (toRecord replies), root.val⟩

theorem mem_window {replies : List Std.Usize} {c : Chal} {j : ℕ} :
    j ∈ window replies c ↔
      ∃ k, k < c.replies_len.val ∧ ∃ h : c.replies_start.val + k < replies.length,
        j = (replies[c.replies_start.val + k]).val := by
  unfold window
  rw [List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [List.mem_iff_getElem] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    rw [List.length_take, List.length_drop] at hk
    refine ⟨k, by omega, by omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
  · rintro ⟨k, hk, hlen, rfl⟩
    refine ⟨replies[c.replies_start.val + k], ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨k, by rw [List.length_take, List.length_drop]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]

theorem toGraph_records (challenges : List Chal) (replies : List Std.Usize) (root : Std.Usize) :
    (toGraph challenges replies root).records = challenges.map (toRecord replies) := rfl

theorem toGraph_length (challenges : List Chal) (replies : List Std.Usize) (root : Std.Usize) :
    (toGraph challenges replies root).records.length = challenges.length := by
  simp [toGraph]

theorem getElem_toGraph (challenges : List Chal) (replies : List Std.Usize) (root : Std.Usize)
    {i : ℕ} (hi : i < challenges.length) :
    (toGraph challenges replies root).records[i]'(by simpa [toGraph] using hi) =
      toRecord replies challenges[i] := by
  simp [toGraph]

/-! ## Scalars -/

theorem usize_le_iff (x y : Std.Usize) : x ≤ y ↔ x.val ≤ y.val := UScalar.le_equiv x y

theorem usize_eq_iff (x y : Std.Usize) : x = y ↔ x.val = y.val := UScalar.eq_equiv x y

/-- Bit `w` of the word `2 ^ v`. -/
theorem testBit_two_pow (v w : ℕ) : (2 ^ v).testBit w = decide (w = v) := by
  rw [Nat.testBit_two_pow]
  exact decide_eq_decide.mpr eq_comm

/-! ## Every relation of a system carries one state count -/

theorem same_states_loop_spec (system : Slice Rel) (states label : Std.Usize)
    (hle : label.val ≤ system.length)
    (hbefore : ∀ a, (h : a < system.length) → a < label.val → system.val[a].states = states) :
    issy.bisimulation.same_states_loop system states label ⦃ b =>
      b = true ↔ ∀ a, (h : a < system.length) → system.val[a].states = states ⦄ := by
  unfold issy.bisimulation.same_states_loop
  apply loop.spec_decr_nat
    (measure := fun label : Std.Usize => system.length - label.val)
    (inv := fun label => label.val ≤ system.length ∧
      ∀ a, (h : a < system.length) → a < label.val → system.val[a].states = states)
    (post := fun b => b = true ↔ ∀ a, (h : a < system.length) → system.val[a].states = states)
    (body := fun label => issy.bisimulation.same_states_loop.body system states label)
    (x := label)
  · intro label' hInv
    obtain ⟨hle', hbefore'⟩ := hInv
    unfold issy.bisimulation.same_states_loop.body
    by_cases hlt : label'.val < system.length
    · have hlt' : label' < Slice.len system := by
        rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [if_pos hlt']
      obtain ⟨s, hs, hsv⟩ := spec_imp_exists (Slice.index_usize_spec system label' hlt)
      have hmax := Slice.length_ineq system
      obtain ⟨label1, hl1, hl1v⟩ :=
        spec_imp_exists (Std.Usize.add_spec (x := label') (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize : Std.Usize).val = 1 := by simp
      have hl1' : label1.val = label'.val + 1 := by rw [hl1v, h1]
      by_cases heq : s.states = states
      · have hb : (s.states != states) = false := by simp [heq]
        simp only [bind_tc_ok, hs, hb, Bool.false_eq_true, ↓reduceIte, hl1, spec_ok]
        refine ⟨⟨by omega, fun a ha halt => ?_⟩, by omega⟩
        rcases Nat.lt_or_ge a label'.val with h | h
        · exact hbefore' a ha h
        · have : a = label'.val := by omega
          subst this
          rw [← hsv]
          exact heq
      · have hb : (s.states != states) = true := by simp [heq]
        simp only [bind_tc_ok, hs, hb, ↓reduceIte, spec_ok]
        constructor
        · intro h
          exact absurd h Bool.false_ne_true
        · intro hall
          exact absurd (hsv ▸ hall label'.val hlt) heq
    · have hlt' : ¬label' < Slice.len system := by
        rw [UScalar.lt_equiv, Slice.len_val]; exact hlt
      rw [if_neg hlt']
      simp only [spec_ok]
      constructor
      · intro _ a ha
        exact hbefore' a ha (by omega)
      · intro _
        trivial
  · exact ⟨hle, hbefore⟩

/-- The generated `same_states` answers `true` exactly when every relation of the system
carries `states` states. -/
theorem same_states_spec (system : Slice Rel) (states : Std.Usize) :
    issy.bisimulation.same_states system states ⦃ b =>
      b = true ↔ ∀ a, (h : a < system.length) → system.val[a].states = states ⦄ := by
  unfold issy.bisimulation.same_states
  exact same_states_loop_spec system states 0#usize (by simp) (fun a _ h => by simp at h)

/-! ## The shape -/

/-- What an accepted shape guarantees: at least one label, equal label counts, a root that
names a record, and one state count per system, positive and within the width. -/
structure Shaped (left right : Slice Rel) (records root : Std.Usize) (ls rs : Std.Usize) :
    Prop where
  left_pos : 0 < left.length
  right_len : right.length = left.length
  root_lt : root.val < records.val
  ls_eq : ∀ h : 0 < left.length, ls = (left.val[0]'h).states
  rs_eq : ∀ h : 0 < right.length, rs = (right.val[0]'h).states
  ls_pos : 0 < ls.val
  ls_le : ls.val ≤ 64
  rs_pos : 0 < rs.val
  rs_le : rs.val ≤ 64
  left_states : ∀ a, (h : a < left.length) → left.val[a].states = ls
  right_states : ∀ a, (h : a < right.length) → right.val[a].states = rs

/-- The generated `shape` never fails, and an accepted shape is shaped. -/
theorem shape_spec (left right : Slice Rel) (records root : Std.Usize) :
    issy.bisimulation.shape left right records root ⦃ r =>
      ∀ ls rs, r = .Ok (ls, rs) → Shaped left right records root ls rs ⦄ := by
  unfold issy.bisimulation.shape
  by_cases hzero : Slice.len left = 0#usize
  · rw [if_pos hzero]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hzero]
  have hpos : 0 < left.length := by
    rw [usize_eq_iff, Slice.len_val] at hzero
    have h0 : (0#usize : Std.Usize).val = 0 := by simp
    rw [h0] at hzero
    omega
  by_cases hlen : (Slice.len right != Slice.len left) = true
  · rw [if_pos hlen]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hlen]
  have hrlen : right.length = left.length := by
    simp only [Bool.not_eq_true, bne_eq_false_iff_eq, usize_eq_iff, Slice.len_val] at hlen
    exact hlen
  have hrpos : 0 < right.length := by rw [hrlen]; exact hpos
  obtain ⟨s, hs, hsv⟩ := spec_imp_exists (Slice.index_usize_spec left 0#usize (by simpa using hpos))
  obtain ⟨s1, hs1, hs1v⟩ :=
    spec_imp_exists (Slice.index_usize_spec right 0#usize (by simpa using hrpos))
  simp only [bind_tc_ok, hs, hs1]
  by_cases hs0 : s.states = 0#usize
  · rw [if_pos hs0]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hs0]
  by_cases hs64 : s.states > issy.bisimulation.SPOILER_MAX_STATES
  · rw [if_pos hs64]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hs64]
  by_cases hs10 : s1.states = 0#usize
  · rw [if_pos hs10]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hs10]
  by_cases hs164 : s1.states > issy.bisimulation.SPOILER_MAX_STATES
  · rw [if_pos hs164]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hs164]
  by_cases hroot : root >= records
  · rw [if_pos hroot]
    simp only [spec_ok]
    intro _ _ h
    cases h
  rw [if_neg hroot]
  obtain ⟨b, hb, hbiff⟩ := spec_imp_exists (same_states_spec left s.states)
  simp only [bind_tc_ok, hb]
  by_cases hbt : b = true
  · rw [if_pos hbt]
    obtain ⟨b1, hb1, hb1iff⟩ := spec_imp_exists (same_states_spec right s1.states)
    simp only [bind_tc_ok, hb1]
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t]
      simp only [spec_ok]
      intro ls rs h
      cases h
      have hmax : issy.bisimulation.SPOILER_MAX_STATES.val = 64 := by
        simp [issy.bisimulation.SPOILER_MAX_STATES]
      have hs0' : s.states.val ≠ 0 := fun h => hs0 ((usize_eq_iff _ _).mpr (by simpa using h))
      have hs10' : s1.states.val ≠ 0 := fun h => hs10 ((usize_eq_iff _ _).mpr (by simpa using h))
      have hs64' : s.states.val ≤ 64 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hmax] at hs64
        omega
      have hs164' : s1.states.val ≤ 64 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hmax] at hs164
        omega
      refine ⟨hpos, hrlen, ?_, fun _ => ?_, fun _ => ?_, by omega, hs64', by omega, hs164',
        hbiff.mp hbt, hb1iff.mp hb1t⟩
      · rw [ge_iff_le, usize_le_iff] at hroot
        omega
      · rw [hsv]
        simp
      · rw [hs1v]
        simp
    · rw [if_neg hb1t]
      simp only [spec_ok]
      intro _ _ h
      cases h
  · rw [if_neg hbt]
    simp only [spec_ok]
    intro _ _ h
    cases h


/-! ## The cited replies -/

/-- The index cited at offset `k` of a record's window; zero out of range. -/
def cite (replies : List Std.Usize) (c : Chal) (k : ℕ) : ℕ :=
  (replies.getD (c.replies_start.val + k) 0#usize).val

/-- The record at index `j`; the citing record itself out of range. -/
def at' (challenges : List Chal) (c : Chal) (j : ℕ) : Chal := challenges.getD j c

/-- The record answering a citation at an offset in the reply window. -/
def citedAnswer (challenges : List Chal) (replies : List Std.Usize) (c : Chal) (k : ℕ) : Chal :=
  at' challenges c (cite replies c k)

/-- The largest depth in a citation prefix, with zero for the empty prefix. -/
def citedDepth (challenges : List Chal) (replies : List Std.Usize) (c : Chal) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (citedDepth challenges replies c k) (citedAnswer challenges replies c k).depth.val

/-- Local conditions for a challenge to pass the native checker. All indices in these
conditions are natural numbers. The defender's machine steps are exactly the reply states
carried by the cited records. -/
structure WireRecord (left right : List Rel) (challenges : List Chal) (replies : List Std.Usize)
    (ls rs index : ℕ) (c : Chal) : Prop where
  left_lt : c.left.val < ls
  right_lt : c.right.val < rs
  label_lt : c.label.val < left.length
  target_lt : c.target.val < (if c.from_left then ls else rs)
  mover_step : if c.from_left then (machine left).step c.left.val c.label.val c.target.val
    else (machine right).step c.right.val c.label.val c.target.val
  window_le : c.replies_start.val + c.replies_len.val ≤ replies.length
  cited_prior : ∀ k, k < c.replies_len.val → cite replies c k < index
  cited_key : ∀ k, k < c.replies_len.val → key c (citedAnswer challenges replies c k) = c.target
  reply_unique : ∀ k l, k < l → l < c.replies_len.val →
    reply c (citedAnswer challenges replies c k) ≠ reply c (citedAnswer challenges replies c l)
  defender_exact : ∀ state,
    (if c.from_left then (machine right).step c.right.val c.label.val state
      else (machine left).step c.left.val c.label.val state) ↔
      ∃ k, k < c.replies_len.val ∧ (reply c (citedAnswer challenges replies c k)).val = state
  depth_eq : c.depth.val = 1 + citedDepth challenges replies c c.replies_len.val

/-- Shape, local record conditions, and uniqueness of the pair attached to each record. -/
structure StrongWire (left right : Slice Rel) (challenges : Slice Chal) (replies : Slice Std.Usize)
    (root ls rs : Std.Usize) : Prop where
  shape : Shaped left right (Slice.len challenges) root ls rs
  record : ∀ i (hi : i < challenges.length),
    WireRecord left.val right.val challenges.val replies.val ls.val rs.val i challenges.val[i]
  pair_unique : ∀ i j (hi : i < challenges.length) (hj : j < challenges.length), i < j →
    (challenges.val[i].left, challenges.val[i].right) ≠ (challenges.val[j].left, challenges.val[j].right)

/-- The first `o` citations of `c`, placed at position `index`, name earlier records that
carry the challenged target and are no deeper than `deepest`, and `covered` holds only
the replies those records answer. -/
def Cited (challenges : List Chal) (replies : List Std.Usize) (index : ℕ) (c : Chal)
    (covered : Std.U64) (deepest : Std.Usize) (o : ℕ) : Prop :=
  (∀ k, k < o → cite replies c k < index ∧
      key c (at' challenges c (cite replies c k)) = c.target ∧
      (at' challenges c (cite replies c k)).depth.val ≤ deepest.val) ∧
    ∀ b, covered.val.testBit b = true →
      ∃ k, k < o ∧ (reply c (at' challenges c (cite replies c k))).val = b

theorem cite_eq {replies : List Std.Usize} {c : Chal} {k : ℕ}
    (h : c.replies_start.val + k < replies.length) :
    cite replies c k = (replies[c.replies_start.val + k]).val := by
  simp [cite, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem at'_eq {challenges : List Chal} {c : Chal} {j : ℕ} (h : j < challenges.length) :
    at' challenges c j = challenges[j] := by
  simp [at', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]


/-- The word `2 ^ v` masked against a word is zero exactly when bit `v` is clear. -/
theorem and_pow_eq_zero (x i : Std.U64) {v : ℕ} (hi : i.val = 2 ^ v) :
    (x &&& i) = 0#u64 ↔ x.val.testBit v = false := by
  rw [UScalar.eq_equiv, UScalar.val_and, hi, Nat.and_two_pow]
  have h0 : (0#u64 : Std.U64).val = 0 := by simp
  rw [h0]
  cases x.val.testBit v <;> simp

theorem testBit_or_pow (covered bit : Std.U64) {r b : ℕ} (hbit : bit.val = 2 ^ r) :
    (covered ||| bit).val.testBit b = true ↔ covered.val.testBit b = true ∨ b = r := by
  rw [UScalar.val_or, Nat.testBit_lor, hbit, testBit_two_pow]
  simp

/-- The mask also contains every reply processed so far. The duplicate test makes the
reply states distinct, and the maximum tracks the actual depths in this prefix. -/
private structure CitationDetails (challenges : List Chal) (replies : List Std.Usize) (c : Chal)
    (covered : Std.U64) (deepest : Std.Usize) (count : ℕ) : Prop where
  present : ∀ k, k < count →
    covered.val.testBit (reply c (citedAnswer challenges replies c k)).val = true
  unique : ∀ k l, k < l → l < count →
    reply c (citedAnswer challenges replies c k) ≠ reply c (citedAnswer challenges replies c l)
  depth : deepest.val = citedDepth challenges replies c count

/-- A caller resuming the loop can rely on `Cited` alone. When the starting mask and
depth also satisfy `CitationDetails`, each iteration preserves those facts as well. -/
private theorem cited_loop_details (challenges : Slice Chal) (replies : Slice Std.Usize) (index : Std.Usize)
    (defender : Std.U64) (record1 : Chal) (hidx : index.val < challenges.length)
    (hrange : record1.replies_start.val + record1.replies_len.val ≤ replies.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      (challenges.val[j]).left.val < 64 ∧ (challenges.val[j]).right.val < 64)
    (covered : Std.U64) (deepest offset : Std.Usize)
    (hoff : offset.val ≤ record1.replies_len.val)
    (hinv : Cited challenges.val replies.val index.val record1 covered deepest offset.val) :
    issy.bisimulation.cited_loop record1 challenges replies index defender covered deepest
      offset ⦃ r => ∀ cd, r = core.result.Result.Ok cd →
        Cited challenges.val replies.val index.val record1 cd.1 cd.2 record1.replies_len.val ∧
        (CitationDetails challenges.val replies.val record1 covered deepest offset.val →
          CitationDetails challenges.val replies.val record1 cd.1 cd.2 record1.replies_len.val) ⦄ := by
  let initial := CitationDetails challenges.val replies.val record1 covered deepest offset.val
  unfold issy.bisimulation.cited_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Chal × Std.U64 × Std.Usize × Std.Usize) =>
      record1.replies_len.val - st.2.2.2.val)
    (inv := fun st => st.1 = record1 ∧ st.2.2.2.val ≤ record1.replies_len.val ∧
      Cited challenges.val replies.val index.val record1 st.2.1 st.2.2.1 st.2.2.2.val ∧
      (initial → CitationDetails challenges.val replies.val record1 st.2.1 st.2.2.1 st.2.2.2.val))
    (post := fun r => ∀ cd, r = core.result.Result.Ok cd →
      Cited challenges.val replies.val index.val record1 cd.1 cd.2 record1.replies_len.val ∧
      (initial → CitationDetails challenges.val replies.val record1 cd.1 cd.2 record1.replies_len.val))
    (body := fun st => issy.bisimulation.cited_loop.body challenges replies index defender
      st.1 st.2.1 st.2.2.1 st.2.2.2)
    (x := (record1, covered, deepest, offset))
  · rintro ⟨rec, cov, dp, off⟩ hInv
    simp only at hInv
    obtain ⟨rfl, hoff', hcited, hdetail⟩ := hInv
    unfold issy.bisimulation.cited_loop.body
    by_cases hlt : off.val < rec.replies_len.val
    · have hlt' : off < rec.replies_len := by rw [UScalar.lt_equiv]; exact hlt
      rw [if_pos hlt']
      have hmax := Slice.length_ineq replies
      obtain ⟨i, hi, hiv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := rec.replies_start) (y := off) (by scalar_tac))
      have hilt : i.val < replies.length := by rw [hiv]; omega
      obtain ⟨ci, hci, hciv⟩ := spec_imp_exists (Slice.index_usize_spec replies i hilt)
      simp only [bind_tc_ok, hi, hci]
      by_cases hge : ci >= index
      · rw [if_pos hge]
        simp only [spec_ok]
        intro cd h
        cases h
      rw [if_neg hge]
      have hcilt : ci.val < index.val := by
        rw [ge_iff_le, usize_le_iff] at hge
        omega
      obtain ⟨answer, hans, hansv⟩ :=
        spec_imp_exists (Slice.index_usize_spec challenges ci (by omega))
      simp only [bind_tc_ok, hans]
      have hidx' : index.val < challenges.val.length := hidx
      have hcite : cite replies.val rec off.val = ci.val := by
        rw [hciv]
        simp only [cite, List.getD_eq_getElem?_getD]
        rw [← hiv, List.getElem?_eq_getElem hilt]
        rfl
      have hat : at' challenges.val rec ci.val = answer := by
        rw [at'_eq (by omega), hansv]
      obtain ⟨hl64, hr64⟩ := hprev ci.val hcilt (by omega)
      rw [← hansv] at hl64 hr64
      obtain ⟨off1, hoff1, hoff1v⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := off) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize : Std.Usize).val = 1 := by simp
      have hoff1' : off1.val = off.val + 1 := by rw [hoff1v, h1]
      have step : ∀ (b : Bool) (keyv replyv : Std.Usize), rec.from_left = b →
          key rec answer = keyv → reply rec answer = replyv → replyv.val < 64 →
          spec (do
            if keyv != rec.target
            then ok (done (core.result.Result.Err issy.bisimulation.Fault.Key))
            else
              let i1 ← 1#u64 <<< replyv
              let i2 ← lift (defender &&& i1)
              if i2 = 0#u64
              then ok (done (core.result.Result.Err issy.bisimulation.Fault.Invented))
              else
                let i3 ← lift (cov &&& i1)
                if i3 != 0#u64
                then ok (done (core.result.Result.Err issy.bisimulation.Fault.Duplicate))
                else
                  let covered1 ← lift (cov ||| i1)
                  let deepest1 ←
                    if answer.depth > dp
                    then ok answer.depth
                    else ok dp
                  let offset1 ← off + 1#usize
                  ok (cont ({ rec with from_left := b }, covered1, deepest1, offset1)))
            (fun r => match r with
              | .done y => ∀ cd : Std.U64 × Std.Usize, y = core.result.Result.Ok cd →
                  Cited challenges.val replies.val index.val rec cd.1 cd.2 rec.replies_len.val ∧
                  (initial → CitationDetails challenges.val replies.val rec cd.1 cd.2 rec.replies_len.val)
              | .cont st' => (st'.1 = rec ∧ st'.2.2.2.val ≤ rec.replies_len.val ∧
                  Cited challenges.val replies.val index.val rec st'.2.1 st'.2.2.1 st'.2.2.2.val ∧
                  (initial → CitationDetails challenges.val replies.val rec st'.2.1 st'.2.2.1 st'.2.2.2.val)) ∧
                  rec.replies_len.val - st'.2.2.2.val < rec.replies_len.val - off.val) := by
        intro b keyv replyv hb hkey hreply hlt64
        by_cases hk : keyv != rec.target
        · rw [if_pos hk]
          simp only [spec_ok]
          intro cd h
          cases h
        rw [if_neg hk]
        have hkeq : keyv = rec.target := by
          simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hk
        obtain ⟨i1, hi1, hi1v⟩ := FixedBitRows.shift_one_val replyv hlt64
        simp only [bind_tc_ok, hi1, lift]
        by_cases hinv : (defender &&& i1) = 0#u64
        · rw [if_pos hinv]
          simp only [spec_ok]
          intro cd h
          cases h
        rw [if_neg hinv]
        by_cases hdup : (cov &&& i1) != 0#u64
        · rw [if_pos hdup]
          simp only [spec_ok]
          intro cd h
          cases h
        rw [if_neg hdup]
        have hstate : ({ rec with from_left := b } : Chal) = rec := by
          rw [← hb]
        obtain ⟨hcs, hcb⟩ := hcited
        have hcov1 : ∀ w, (cov ||| i1).val.testBit w = true ↔
            cov.val.testBit w = true ∨ w = replyv.val := by
          intro w
          exact testBit_or_pow cov i1 hi1v
        have hnew : ∀ d1 : Std.Usize, d1.val = max dp.val answer.depth.val →
            (({ rec with from_left := b } : Chal) = rec ∧ off1.val ≤ rec.replies_len.val ∧
              Cited challenges.val replies.val index.val rec (cov ||| i1) d1 off1.val ∧
              (initial → CitationDetails challenges.val replies.val rec (cov ||| i1) d1 off1.val)) ∧
              rec.replies_len.val - off1.val < rec.replies_len.val - off.val := by
          intro d1 hd1
          refine ⟨⟨hstate, by omega, ⟨fun k hk => ?_, fun w hw => ?_⟩, ?_⟩, by omega⟩
          · rcases Nat.lt_or_ge k off.val with hko | hko
            · obtain ⟨h1, h2, h3⟩ := hcs k hko
              exact ⟨h1, h2, by omega⟩
            · have hkeq' : k = off.val := by omega
              subst hkeq'
              rw [hcite, hat]
              exact ⟨hcilt, hkey.trans hkeq, by omega⟩
          · rcases (hcov1 w).mp hw with hold | rfl
            · obtain ⟨k, hk, hkr⟩ := hcb w hold
              exact ⟨k, by omega, hkr⟩
            · exact ⟨off.val, by omega, by rw [hcite, hat, hreply]⟩
          · intro hp
            have old := hdetail hp
            have hanswer : citedAnswer challenges.val replies.val rec off.val = answer := by
              rw [citedAnswer, hcite, hat]
            rw [hoff1']
            refine ⟨?_, ?_, by rw [citedDepth, hanswer, hd1, old.depth]⟩
            · intro k hk
              apply (hcov1 _).mpr
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
              · exact Or.inl (old.present k h)
              · exact Or.inr (by rw [hanswer, hreply])
            · intro k l hkl hl
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | rfl
              · exact old.unique k l hkl h
              · have clear : cov.val.testBit replyv.val = false :=
                  (and_pow_eq_zero cov i1 hi1v).mp
                    (by simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hdup)
                intro he
                have set := old.present k hkl
                rw [he, hanswer, hreply, clear] at set
                contradiction
        by_cases hd : answer.depth > dp
        · rw [if_pos hd]
          simp only [bind_tc_ok, hoff1, spec_ok]
          exact hnew answer.depth (by rw [gt_iff_lt, UScalar.lt_equiv] at hd; omega)
        · rw [if_neg hd]
          simp only [bind_tc_ok, hoff1, spec_ok]
          exact hnew dp (by rw [gt_iff_lt, UScalar.lt_equiv] at hd; omega)
      cases hfl : rec.from_left
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
        convert step false answer.right answer.left hfl (by simp [key, hfl]) (by simp [reply, hfl]) hl64 using 1
        all_goals first | rfl | (funext r; cases r <;> rfl)
      · simp only [↓reduceIte, bind_tc_ok]
        convert step true answer.left answer.right hfl (by simp [key, hfl]) (by simp [reply, hfl]) hr64 using 1
        all_goals first | rfl | (funext r; cases r <;> rfl)
    · have hlt' : ¬off < rec.replies_len := by rw [UScalar.lt_equiv]; exact hlt
      rw [if_neg hlt']
      simp only [spec_ok]
      intro cd h
      cases h
      have : off.val = rec.replies_len.val := by omega
      rw [← this]
      exact ⟨hcited, hdetail⟩
  · exact ⟨rfl, hoff, hinv, id⟩

theorem cited_loop_spec (challenges : Slice Chal) (replies : Slice Std.Usize) (index : Std.Usize)
    (defender : Std.U64) (record1 : Chal) (hidx : index.val < challenges.length)
    (hrange : record1.replies_start.val + record1.replies_len.val ≤ replies.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      (challenges.val[j]).left.val < 64 ∧ (challenges.val[j]).right.val < 64)
    (covered : Std.U64) (deepest offset : Std.Usize)
    (hoff : offset.val ≤ record1.replies_len.val)
    (hinv : Cited challenges.val replies.val index.val record1 covered deepest offset.val) :
    issy.bisimulation.cited_loop record1 challenges replies index defender covered deepest
      offset ⦃ r => ∀ cd, r = core.result.Result.Ok cd →
        Cited challenges.val replies.val index.val record1 cd.1 cd.2 record1.replies_len.val ⦄ := by
  exact spec_mono (cited_loop_details challenges replies index defender record1 hidx
    hrange hprev covered deepest offset hoff hinv) fun _ h cd e => (h cd e).1

private theorem cited_details (challenges : Slice Chal) (replies : Slice Std.Usize) (index : Std.Usize)
    (defender : Std.U64) (record1 : Chal) (hidx : index.val < challenges.length)
    (hrange : record1.replies_start.val + record1.replies_len.val ≤ replies.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      (challenges.val[j]).left.val < 64 ∧ (challenges.val[j]).right.val < 64) :
    issy.bisimulation.cited record1 challenges replies index defender ⦃ r =>
      ∀ cd, r = core.result.Result.Ok cd →
        Cited challenges.val replies.val index.val record1 cd.1 cd.2 record1.replies_len.val ∧
        CitationDetails challenges.val replies.val record1 cd.1 cd.2 record1.replies_len.val ⦄ := by
  unfold issy.bisimulation.cited
  refine spec_mono (cited_loop_details challenges replies index defender record1 hidx hrange
    hprev 0#u64 0#usize 0#usize (by simp)
    ⟨fun k hk => by simp at hk, fun b hb => by simp at hb⟩)
    fun _ h cd e => ⟨(h cd e).1, (h cd e).2 ?_⟩
  exact ⟨fun _ hk => by simp at hk, fun _ _ _ hl => by simp at hl, by simp [citedDepth]⟩

/-- The generated `cited` accepts only citations of earlier records that carry the
challenged target, and its mask lists only the replies they answer. -/
theorem cited_spec (challenges : Slice Chal) (replies : Slice Std.Usize) (index : Std.Usize)
    (defender : Std.U64) (record1 : Chal) (hidx : index.val < challenges.length)
    (hrange : record1.replies_start.val + record1.replies_len.val ≤ replies.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      (challenges.val[j]).left.val < 64 ∧ (challenges.val[j]).right.val < 64) :
    issy.bisimulation.cited record1 challenges replies index defender ⦃ r =>
      ∀ cd, r = core.result.Result.Ok cd →
        Cited challenges.val replies.val index.val record1 cd.1 cd.2 record1.replies_len.val ⦄ := by
  unfold issy.bisimulation.cited
  refine cited_loop_spec challenges replies index defender record1 hidx hrange hprev 0#u64 0#usize
    0#usize (by simp) ⟨fun k hk => by simp at hk, fun b hb => by simp at hb⟩


/-! ## Record obligations -/

/-- Acceptance obligations in the machine representation. -/
def Checked (left right : List Rel) (challenges : List Chal) (replies : List Std.Usize)
    (index : ℕ) (c : Chal) : Prop :=
  SpoilerGraph.ValidAt (machine left) (machine right) (challenges.map (toRecord replies))
    index (toRecord replies c)

theorem checked_of_cited {left right : List Rel} {challenges : List Chal}
    {replies : List Std.Usize} {index : ℕ} {c : Chal} {defender : Std.U64}
    {deepest : Std.Usize} (hidx : index < challenges.length)
    (hrange : c.replies_start.val + c.replies_len.val ≤ replies.length)
    (hcited : Cited challenges replies index c defender deepest c.replies_len.val)
    (hdepth : deepest.val < c.depth.val)
    (hleft : c.from_left = true → (machine left).step c.left.val c.label.val c.target.val ∧
      ∀ b, (machine right).step c.right.val c.label.val b → defender.val.testBit b = true)
    (hright : c.from_left = false → (machine right).step c.right.val c.label.val c.target.val ∧
      ∀ b, (machine left).step c.left.val c.label.val b → defender.val.testBit b = true) :
    Checked left right challenges replies index c := by
  obtain ⟨hcs, hcb⟩ := hcited
  have hwindow : ∀ k, k < c.replies_len.val → cite replies c k ∈ window replies c := by
    intro k hk
    exact mem_window.mpr ⟨k, hk, by omega, cite_eq (by omega)⟩
  have hanswer : ∀ b, defender.val.testBit b = true →
      ∃ j ∈ window replies c, ∃ hj : j < challenges.length,
        key c challenges[j] = c.target ∧ (reply c challenges[j]).val = b := by
    intro b hb
    obtain ⟨k, hk, hr⟩ := hcb b hb
    obtain ⟨hj, hkey, _⟩ := hcs k hk
    refine ⟨cite replies c k, hwindow k hk, by omega, ?_, ?_⟩
    · simpa only [at'_eq (lt_trans hj hidx)] using hkey
    · simpa only [at'_eq (lt_trans hj hidx)] using hr
  refine ⟨by change 0 < c.depth.val; omega, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨k, hk, hr, rfl⟩ := mem_window.mp hj
    have heq := cite_eq hr
    obtain ⟨hji, _, hd⟩ := hcs k hk
    rw [heq] at hji hd
    refine ⟨by simpa only [List.length_map] using (lt_trans hji hidx), hji, ?_⟩
    simp only [List.getElem_map, toRecord]
    rw [at'_eq (lt_trans hji hidx)] at hd
    omega
  · intro a p' hc
    cases hb : c.from_left <;> simp [toRecord, hb] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨hs, hd⟩ := hleft hb
    refine ⟨hs, fun b hstep => ?_⟩
    obtain ⟨j, hj, hjlen, hk, hr⟩ := hanswer b (hd b hstep)
    refine ⟨j, hj, by simpa using hjlen, ?_, ?_⟩
    · simpa [toRecord, key, hb] using congrArg UScalar.val hk
    · simpa [toRecord, reply, hb] using hr
  · intro a q' hc
    cases hb : c.from_left <;> simp [toRecord, hb] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨hs, hd⟩ := hright hb
    refine ⟨hs, fun b hstep => ?_⟩
    obtain ⟨j, hj, hjlen, hk, hr⟩ := hanswer b (hd b hstep)
    refine ⟨j, hj, by simpa using hjlen, ?_, ?_⟩
    · simpa [toRecord, reply, hb] using hr
    · simpa [toRecord, key, hb] using congrArg UScalar.val hk


private theorem record_tail_spec (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (index : Std.Usize) (c : Chal)
    (mover defender : Std.U64) (bound : Std.Usize)
    {ls rs : Std.Usize} (hcl : c.left.val < ls.val) (hcr : c.right.val < rs.val)
    (hlabel : c.label.val < left.length)
    (hside : bound.val = if c.from_left then ls.val else rs.val)
    (hidx : index.val < challenges.length) (hbound : bound.val ≤ 64)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      challenges.val[j].left.val < 64 ∧ challenges.val[j].right.val < 64)
    (hleft : c.from_left = true →
      (mover.val.testBit c.target.val = true →
        (machine left.val).step c.left.val c.label.val c.target.val) ∧
      ∀ b, (machine right.val).step c.right.val c.label.val b ↔ defender.val.testBit b = true)
    (hright : c.from_left = false →
      (mover.val.testBit c.target.val = true →
        (machine right.val).step c.right.val c.label.val c.target.val) ∧
      ∀ b, (machine left.val).step c.left.val c.label.val b ↔ defender.val.testBit b = true) :
    (do
      if c.target >= bound then ok (core.result.Result.Err issy.bisimulation.Fault.Target)
      else
        let bit ← 1#u64 <<< c.target
        let present ← lift (mover &&& bit)
        if present = 0#u64 then ok (core.result.Result.Err issy.bisimulation.Fault.Target)
        else
          if c.replies_start > Slice.len replies then ok (core.result.Result.Err issy.bisimulation.Fault.Replies)
          else
            let remaining ← Slice.len replies - c.replies_start
            if c.replies_len > remaining then ok (core.result.Result.Err issy.bisimulation.Fault.Replies)
            else
              let found ← issy.bisimulation.cited c challenges replies index defender
              match found with
              | .Ok found =>
                let (covered, deepest) := found
                if covered != defender then ok (core.result.Result.Err issy.bisimulation.Fault.Omitted)
                else if c.depth = 0#usize then ok (core.result.Result.Err issy.bisimulation.Fault.Depth)
                else
                  let depth ← c.depth - 1#usize
                  if depth != deepest then ok (core.result.Result.Err issy.bisimulation.Fault.Depth)
                  else ok (core.result.Result.Ok ())
              | .Err fault => ok (core.result.Result.Err fault)) ⦃ r => r = core.result.Result.Ok () →
      Checked left.val right.val challenges.val replies.val index.val c ∧
      WireRecord left.val right.val challenges.val replies.val ls.val rs.val index.val c ⦄ := by
  by_cases ht : c.target >= bound
  · simp only [ht, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg ht]
  have ht64 : c.target.val < 64 := by rw [ge_iff_le, usize_le_iff] at ht; omega
  obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val c.target ht64
  simp only [hbit, bind_tc_ok, lift]
  by_cases hm : mover &&& bit = 0#u64
  · simp only [hm, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hm]
  have hmove : mover.val.testBit c.target.val = true := by
    have := (and_pow_eq_zero mover bit hbitv).not.mp hm
    exact Bool.eq_true_of_not_eq_false this
  by_cases hs : c.replies_start > Slice.len replies
  · simp only [hs, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hs]
  have hsle : c.replies_start.val ≤ replies.length := by
    rw [gt_iff_lt, UScalar.lt_equiv, Slice.len_val] at hs; omega
  obtain ⟨remaining, hrem, hremv⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len replies) (y := c.replies_start) (by simpa using hsle))
  simp only [hrem, bind_tc_ok]
  by_cases hl : c.replies_len > remaining
  · simp only [hl, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hl]
  have hrange : c.replies_start.val + c.replies_len.val ≤ replies.length := by
    rw [gt_iff_lt, UScalar.lt_equiv] at hl
    rw [Slice.len_val] at hremv
    omega
  obtain ⟨found, hfound, hspec⟩ := spec_imp_exists
    (cited_details challenges replies index defender c hidx hrange hprev)
  simp only [hfound, bind_tc_ok]
  cases found with
  | Err fault => simp only [spec_ok]; intro h; cases h
  | Ok cd =>
    obtain ⟨covered, deepest⟩ := cd
    change (if covered != defender then ok (core.result.Result.Err issy.bisimulation.Fault.Omitted)
      else if c.depth = 0#usize then ok (core.result.Result.Err issy.bisimulation.Fault.Depth)
      else do
        let depth ← c.depth - 1#usize
        if depth != deepest then ok (core.result.Result.Err issy.bisimulation.Fault.Depth)
        else ok (core.result.Result.Ok ())) ⦃ r => r = core.result.Result.Ok () →
          Checked left.val right.val challenges.val replies.val index.val c ∧
          WireRecord left.val right.val challenges.val replies.val ls.val rs.val index.val c ⦄
    obtain ⟨hcited, details⟩ := hspec (covered, deepest) rfl
    by_cases hc : covered != defender
    · simp only [hc, ↓reduceIte, spec_ok]; intro h; cases h
    rw [if_neg hc]
    have hcov : covered = defender := by simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hc
    subst covered
    by_cases hz : c.depth = 0#usize
    · simp only [hz, ↓reduceIte, spec_ok]; intro h; cases h
    rw [if_neg hz]
    have hpos : 0 < c.depth.val := by
      rw [usize_eq_iff] at hz
      have h0 : (0#usize : Std.Usize).val = 0 := by simp
      rw [h0] at hz
      omega
    obtain ⟨depth, hd, hdv⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := c.depth) (y := 1#usize) (by simp; omega))
    simp only [hd, bind_tc_ok]
    by_cases heq : depth != deepest
    · simp only [heq, ↓reduceIte, spec_ok]; intro h; cases h
    rw [if_neg heq]
    have heq' : depth = deepest := by simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using heq
    have h1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [heq', h1] at hdv
    simp only [spec_ok]
    intro _
    constructor
    · exact checked_of_cited hidx hrange hcited (by change deepest.val < c.depth.val; omega)
        (fun hb => ⟨(hleft hb).1 hmove, fun b => ((hleft hb).2 b).mp⟩)
        (fun hb => ⟨(hright hb).1 hmove, fun b => ((hright hb).2 b).mp⟩)
    · refine ⟨hcl, hcr, hlabel, ?_, ?_, hrange, fun k hk => (hcited.1 k hk).1,
        fun k hk => (hcited.1 k hk).2.1, details.unique, ?_, ?_⟩
      · rw [← hside]
        rw [ge_iff_le, usize_le_iff] at ht
        exact Nat.lt_of_not_ge ht
      · split
        · exact (hleft ‹_›).1 hmove
        · exact (hright (Bool.eq_false_iff.mpr ‹_›)).1 hmove
      · intro b
        have hdef : (if c.from_left then (machine right.val).step c.right.val c.label.val b
            else (machine left.val).step c.left.val c.label.val b) ↔ defender.val.testBit b = true := by
          split
          · exact (hleft ‹_›).2 b
          · exact (hright (Bool.eq_false_iff.mpr ‹_›)).2 b
        rw [hdef]
        exact ⟨hcited.2 b, fun ⟨k, hk, e⟩ => e ▸ details.present k hk⟩
      · have hd' : deepest.val = citedDepth challenges.val replies.val c c.replies_len.val :=
          details.depth
        omega

private theorem check_record_details (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (index : Std.Usize) (seen : Array Std.U64 64#usize)
    {records root ls rs : Std.Usize} (hshape : Shaped left right records root ls rs)
    (hidx : index.val < challenges.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      challenges.val[j].left.val < 64 ∧ challenges.val[j].right.val < 64) :
    issy.bisimulation.check_record left right challenges replies index seen ⦃ r =>
      r = core.result.Result.Ok () →
        challenges.val[index.val].left.val < 64 ∧ challenges.val[index.val].right.val < 64 ∧
        Checked left.val right.val challenges.val replies.val index.val challenges.val[index.val] ∧
        WireRecord left.val right.val challenges.val replies.val ls.val rs.val index.val challenges.val[index.val] ∧
        (FixedBitRows.arow seen challenges.val[index.val].left.val).val.testBit
          challenges.val[index.val].right.val = false ⦄ := by
  unfold issy.bisimulation.check_record
  have hlpos := hshape.left_pos
  have hrpos : 0 < right.length := by rw [hshape.right_len]; exact hlpos
  obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges index hidx)
  obtain ⟨l, hl, hlv⟩ := spec_imp_exists (Slice.index_usize_spec left 0#usize (by simpa using hlpos))
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Slice.index_usize_spec right 0#usize (by simpa using hrpos))
  have hls : l.states = ls := by rw [hlv]; simpa using (hshape.ls_eq hlpos).symm
  have hrs : r.states = rs := by rw [hrv]; simpa using (hshape.rs_eq hrpos).symm
  simp only [hc, hl, hr, bind_tc_ok]
  by_cases hcl : c.left >= l.states
  · simp only [hcl, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hcl]
  by_cases hcr : c.right >= r.states
  · simp only [hcr, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hcr]
  have hcl' : c.left.val < ls.val := by
    rw [ge_iff_le, usize_le_iff, hls] at hcl
    exact Nat.lt_of_not_ge hcl
  have hcr' : c.right.val < rs.val := by
    rw [ge_iff_le, usize_le_iff, hrs] at hcr
    exact Nat.lt_of_not_ge hcr
  have hcl64 := Nat.lt_of_lt_of_le hcl' hshape.ls_le
  have hcr64 := Nat.lt_of_lt_of_le hcr' hshape.rs_le
  by_cases hlabel : c.label >= Slice.len left
  · simp only [hlabel, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hlabel]
  have hlabelL : c.label.val < left.length := by
    rw [ge_iff_le, usize_le_iff, Slice.len_val] at hlabel; omega
  have hlabelR : c.label.val < right.length := by rw [hshape.right_len]; exact hlabelL
  obtain ⟨seenrow, hseen, hseenv⟩ := FixedBitRows.index_eq_arow seen c.left hcl64
  obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val c.right hcr64
  simp only [hseen, hbit, bind_tc_ok, lift]
  by_cases hrepeat : seenrow &&& bit != 0#u64
  · simp only [hrepeat, ↓reduceIte, spec_ok]; intro h; cases h
  rw [if_neg hrepeat]
  have clear : (FixedBitRows.arow seen c.left.val).val.testBit c.right.val = false := by
    rw [← hseenv, ← and_pow_eq_zero seenrow bit hbitv]
    simpa only [Bool.not_eq_true, bne_eq_false_iff_eq] using hrepeat
  obtain ⟨lr, hlr, hlrv⟩ := spec_imp_exists (Slice.index_usize_spec left c.label hlabelL)
  obtain ⟨rr, hrr, hrrv⟩ := spec_imp_exists (Slice.index_usize_spec right c.label hlabelR)
  obtain ⟨lm, hlm, hlmv⟩ := FixedBitRows.index_eq_arow lr.rows c.left hcl64
  obtain ⟨rm, hrm, hrmv⟩ := FixedBitRows.index_eq_arow rr.rows c.right hcr64
  have hrowL : lm = row left.val[c.label.val] c.left.val := by rw [hlmv, hlrv]; rfl
  have hrowR : rm = row right.val[c.label.val] c.right.val := by rw [hrmv, hrrv]; rfl
  have hdefL : ∀ b, (machine left.val).step c.left.val c.label.val b ↔ lm.val.testBit b = true := by
    rw [hrowL]
    exact fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlabelL, h⟩⟩
  have hdefR : ∀ b, (machine right.val).step c.right.val c.label.val b ↔ rm.val.testBit b = true := by
    rw [hrowR]
    exact fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlabelR, h⟩⟩
  have finish : ∀ result : core.result.Result Unit issy.bisimulation.Fault,
      (result = .Ok () → Checked left.val right.val challenges.val replies.val index.val c ∧
        WireRecord left.val right.val challenges.val replies.val ls.val rs.val index.val c) →
      result = .Ok () → challenges.val[index.val].left.val < 64 ∧
        challenges.val[index.val].right.val < 64 ∧
        Checked left.val right.val challenges.val replies.val index.val challenges.val[index.val] ∧
        WireRecord left.val right.val challenges.val replies.val ls.val rs.val index.val challenges.val[index.val] ∧
        (FixedBitRows.arow seen challenges.val[index.val].left.val).val.testBit
          challenges.val[index.val].right.val = false := by
    intro result hresult hok
    rw [← hcv]
    exact ⟨hcl64, hcr64, (hresult hok).1, (hresult hok).2, clear⟩
  cases hb : c.from_left
  · simp only [Bool.false_eq_true, ↓reduceIte, hlr, hrr, hlm, hrm, bind_tc_ok]
    have htail := record_tail_spec left right challenges replies index c rm lm r.states
      hcl' hcr' hlabelL (by simp [hb, hrs]) hidx
      (by rw [hrs]; exact hshape.rs_le) hprev (by simp [hb]) (fun _ => ⟨(hdefR _).mpr, hdefL⟩)
    convert spec_mono htail finish using 1
    all_goals first | rfl | (simp only [← hb, lift, bind_tc_ok]; rfl)
  · simp only [↓reduceIte, hlr, hrr, hlm, hrm, bind_tc_ok]
    have htail := record_tail_spec left right challenges replies index c lm rm l.states
      hcl' hcr' hlabelL (by simp [hb, hls]) hidx
      (by rw [hls]; exact hshape.ls_le) hprev (fun _ => ⟨(hdefL _).mpr, hdefR⟩) (by simp [hb])
    convert spec_mono htail finish using 1
    all_goals first | rfl | (simp only [← hb, lift, bind_tc_ok]; rfl)


/-- A successful record is in range and satisfies the abstract local rule. -/
theorem check_record_spec (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (index : Std.Usize) (seen : Array Std.U64 64#usize)
    {records root ls rs : Std.Usize} (hshape : Shaped left right records root ls rs)
    (hidx : index.val < challenges.length)
    (hprev : ∀ j, j < index.val → (h : j < challenges.length) →
      challenges.val[j].left.val < 64 ∧ challenges.val[j].right.val < 64) :
    issy.bisimulation.check_record left right challenges replies index seen ⦃ r =>
      r = core.result.Result.Ok () →
        challenges.val[index.val].left.val < 64 ∧ challenges.val[index.val].right.val < 64 ∧
        Checked left.val right.val challenges.val replies.val index.val challenges.val[index.val] ⦄ := by
  refine spec_mono (check_record_details left right challenges replies index seen hshape hidx hprev) ?_
  rintro _ h ok
  obtain ⟨hl, hr, hc, _⟩ := h ok
  exact ⟨hl, hr, hc⟩

/-- The accepted prefix supplies both safe indices and the local graph rule. -/
def Prefix (left right : List Rel) (challenges : List Chal) (replies : List Std.Usize)
    (count : ℕ) : Prop :=
  ∀ j, j < count → (hj : j < challenges.length) →
    challenges[j].left.val < 64 ∧ challenges[j].right.val < 64 ∧
    Checked left right challenges replies j challenges[j]

/-- The seen array has one bit for each pair in the processed prefix. -/
def SeenPrefix (challenges : List Chal) (seen : Array Std.U64 64#usize) (count : ℕ) :
    Prop :=
  ∀ x y, (FixedBitRows.arow seen x).val.testBit y = true ↔
    ∃ i, ∃ hi : i < challenges.length,
      i < count ∧ challenges[i].left.val = x ∧ challenges[i].right.val = y

theorem seenPrefix_set {challenges : List Chal} (seen : Array Std.U64 64#usize)
    (index : ℕ) (hidx : index < challenges.length) (c : Chal) (hc : c = challenges[index])
    (hleft : c.left.val < 64) (bit : Std.U64) (hbit : bit.val = 2 ^ c.right.val)
    (hprefix : SeenPrefix challenges seen index) :
    SeenPrefix challenges (seen.set c.left (FixedBitRows.arow seen c.left.val ||| bit)) (index + 1) := by
  intro x y
  have hmask :
      (FixedBitRows.arow (seen.set c.left (FixedBitRows.arow seen c.left.val ||| bit)) x).val.testBit y =
          true ↔ (FixedBitRows.arow seen x).val.testBit y = true ∨ x = c.left.val ∧ y = c.right.val := by
    rw [FixedBitRows.arow_set _ _ _ hleft]
    by_cases hx : x = c.left.val
    · rw [if_pos hx, testBit_or_pow _ _ hbit, hx]
      simp
    · simp [hx]
  rw [hmask, hprefix]
  constructor
  · rintro (⟨j, hj, hbefore, hx, hy⟩ | ⟨rfl, rfl⟩)
    · exact ⟨j, hj, by omega, hx, hy⟩
    · exact ⟨index, hidx, by omega, by rw [hc], by rw [hc]⟩
  · rintro ⟨j, hj, hbefore, hx, hy⟩
    rcases Nat.lt_or_ge j index with h | h
    · exact Or.inl ⟨j, hj, h, hx, hy⟩
    · have he : j = index := by omega
      subst j
      rw [← hc] at hx hy
      exact Or.inr ⟨hx.symm, hy.symm⟩

private structure WirePrefix (left right : List Rel) (challenges : List Chal)
    (replies : List Std.Usize) (ls rs count : ℕ) : Prop where
  record : ∀ i, i < count → (hi : i < challenges.length) →
    WireRecord left right challenges replies ls rs i challenges[i]
  unique : ∀ i j (hi : i < challenges.length) (hj : j < challenges.length), i < j → j < count →
    (challenges[i].left, challenges[i].right) ≠ (challenges[j].left, challenges[j].right)

private theorem WirePrefix.extend {left right : List Rel} {challenges : List Chal}
    {replies : List Std.Usize} {ls rs count : ℕ} {seen : Array Std.U64 64#usize}
    (prefixRows : WirePrefix left right challenges replies ls rs count)
    (bits : SeenPrefix challenges seen count) (hcount : count < challenges.length)
    (rowOk : WireRecord left right challenges replies ls rs count challenges[count])
    (clear : (FixedBitRows.arow seen challenges[count].left.val).val.testBit
      challenges[count].right.val = false) :
    WirePrefix left right challenges replies ls rs (count + 1) := by
  constructor
  · intro i h hlen
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact prefixRows.record i h hlen
    · exact rowOk
  · intro i j hi hj hij h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact prefixRows.unique i j hi hj hij h
    · intro e
      obtain ⟨hl, hr⟩ := Prod.mk.inj e
      have set := (bits _ _).mpr ⟨i, hi, hij, congrArg UScalar.val hl, congrArg UScalar.val hr⟩
      rw [clear] at set
      contradiction

/-- Recover the stronger prefix facts when execution starts with a matching seen table.
The entry point supplies the empty prefix and a zero table. -/
private theorem check_records_loop_details (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (seen : Array Std.U64 64#usize) (index : Std.Usize)
    {records root ls rs : Std.Usize} (hshape : Shaped left right records root ls rs)
    (hle : index.val ≤ challenges.length)
    (hprefix : Prefix left.val right.val challenges.val replies.val index.val) :
    issy.bisimulation.check_records_loop left right challenges replies seen index ⦃ r =>
      r = core.result.Result.Ok () →
        Prefix left.val right.val challenges.val replies.val challenges.length ∧
        (SeenPrefix challenges.val seen index.val ∧
          WirePrefix left.val right.val challenges.val replies.val ls.val rs.val index.val →
          WirePrefix left.val right.val challenges.val replies.val ls.val rs.val challenges.length) ⦄ := by
  let initial := SeenPrefix challenges.val seen index.val ∧
    WirePrefix left.val right.val challenges.val replies.val ls.val rs.val index.val
  unfold issy.bisimulation.check_records_loop
  apply loop.spec_decr_nat
    (measure := fun st : Array Std.U64 64#usize × Std.Usize => challenges.length - st.2.val)
    (inv := fun st => st.2.val ≤ challenges.length ∧
      Prefix left.val right.val challenges.val replies.val st.2.val ∧
      (initial → SeenPrefix challenges.val st.1 st.2.val ∧
        WirePrefix left.val right.val challenges.val replies.val ls.val rs.val st.2.val))
    (post := fun r => r = core.result.Result.Ok () →
      Prefix left.val right.val challenges.val replies.val challenges.length ∧
      (initial → WirePrefix left.val right.val challenges.val replies.val ls.val rs.val challenges.length))
    (body := fun st => issy.bisimulation.check_records_loop.body left right challenges replies st.1 st.2)
    (x := (seen, index))
  · rintro ⟨seen, index⟩ hinv
    change index.val ≤ challenges.length ∧ _ at hinv
    obtain ⟨hle, hp, hdetail⟩ := hinv
    unfold issy.bisimulation.check_records_loop.body
    by_cases hlt : index < Slice.len challenges
    · rw [if_pos hlt]
      have hidx : index.val < challenges.length := by
        rwa [UScalar.lt_equiv, Slice.len_val] at hlt
      obtain ⟨result, hresult, hspec⟩ := spec_imp_exists
        (check_record_details left right challenges replies index seen hshape hidx
          (fun j hj hjlen => ⟨(hp j hj hjlen).1, (hp j hj hjlen).2.1⟩))
      simp only [hresult, bind_tc_ok]
      cases result with
      | Err fault => simp only [spec_ok]; intro h; cases h
      | Ok u =>
        cases u
        obtain ⟨hcl, hcr, hchecked, hwire, hclear⟩ := hspec rfl
        obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges index hidx)
        rw [← hcv] at hcl hcr hchecked
        obtain ⟨bit, hbit, hbitv⟩ := FixedBitRows.shift_one_val c.right hcr
        obtain ⟨seenrow, hseen, hseenv⟩ := FixedBitRows.index_eq_arow seen c.left hcl
        obtain ⟨updated, hupdate, hupdatev⟩ := spec_imp_exists
          (Array.update_spec seen c.left (seenrow ||| bit) (by simp; omega))
        have hmax := Slice.length_ineq challenges
        obtain ⟨next, hnext, hnextv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Std.Usize).val = 1 := by simp
        rw [h1] at hnextv
        simp only [hc, hbit, hseen, hupdate, hnext, bind_tc_ok, lift, spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · intro j hj hjlen
          rcases Nat.lt_or_ge j index.val with hbefore | hafter
          · exact hp j hbefore hjlen
          · have heq : j = index.val := by omega
            subst j
            rw [← hcv]
            exact ⟨hcl, hcr, hchecked⟩
        · intro h
          obtain ⟨bits, rows⟩ := hdetail h
          rw [hupdatev, hseenv, hnextv]
          exact ⟨seenPrefix_set seen index.val hidx c hcv hcl bit hbitv bits,
            rows.extend bits hidx hwire hclear⟩
    · rw [if_neg hlt]
      have heq : index.val = challenges.length := by
        rw [UScalar.lt_equiv, Slice.len_val] at hlt; omega
      simp only [spec_ok]
      intro _
      rw [← heq]
      exact ⟨hp, fun h => (hdetail h).2⟩
  · exact ⟨hle, hprefix, id⟩

theorem check_records_loop_spec (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (seen : Array Std.U64 64#usize) (index : Std.Usize)
    {records root ls rs : Std.Usize} (hshape : Shaped left right records root ls rs)
    (hle : index.val ≤ challenges.length)
    (hprefix : Prefix left.val right.val challenges.val replies.val index.val) :
    issy.bisimulation.check_records_loop left right challenges replies seen index ⦃ r =>
      r = core.result.Result.Ok () →
        Prefix left.val right.val challenges.val replies.val challenges.length ⦄ := by
  exact spec_mono (check_records_loop_details left right challenges replies seen index hshape
    hle hprefix) fun _ h ok => (h ok).1

private theorem check_records_details (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) {root ls rs : Std.Usize}
    (hshape : Shaped left right (Slice.len challenges) root ls rs) :
    issy.bisimulation.check_records left right challenges replies ⦃ r =>
      r = core.result.Result.Ok () →
        Prefix left.val right.val challenges.val replies.val challenges.length ∧
        StrongWire left right challenges replies root ls rs ⦄ := by
  unfold issy.bisimulation.check_records
  refine spec_mono (check_records_loop_details left right challenges replies _ 0#usize hshape
    (by simp) (fun _ h _ => by simp at h)) ?_
  intro _ h ok
  obtain ⟨hp, extra⟩ := h ok
  have empty : SeenPrefix challenges.val (Array.repeat 64#usize 0#u64) 0 := by
    intro x y
    rw [FixedBitRows.arow_repeat]
    split <;> simp
  have rows := extra ⟨empty, fun _ h _ => by simp at h, fun _ _ _ _ _ h => by simp at h⟩
  exact ⟨hp, hshape, fun i hi => rows.record i hi hi,
    fun i j hi hj h => rows.unique i j hi hj h hj⟩

theorem check_records_spec (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) {records root ls rs : Std.Usize}
    (hshape : Shaped left right records root ls rs) :
    issy.bisimulation.check_records left right challenges replies ⦃ r =>
      r = core.result.Result.Ok () →
        Prefix left.val right.val challenges.val replies.val challenges.length ⦄ := by
  unfold issy.bisimulation.check_records
  exact check_records_loop_spec left right challenges replies _ 0#usize hshape (by simp)
    (fun j hj _ => by simp at hj)

private theorem check_parts_details (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root : Std.Usize) :
    issy.bisimulation.check_parts left right challenges replies root ⦃ verdict =>
      ∀ depth, verdict = issy.bisimulation.Verdict.Apart depth →
        ∃ hroot : root.val < challenges.length,
          (toGraph challenges.val replies.val root).Valid (machine left.val) (machine right.val) ∧
          depth = challenges.val[root.val].depth ∧
          ∃ ls rs, StrongWire left right challenges replies root ls rs ⦄ := by
  unfold issy.bisimulation.check_parts
  obtain ⟨shape, hs, hshape⟩ := spec_imp_exists (shape_spec left right (Slice.len challenges) root)
  simp only [hs, bind_tc_ok]
  cases shape with
  | Err fault => simp only [spec_ok]; intro depth h; cases h
  | Ok counts =>
    obtain ⟨ls, rs⟩ := counts
    have hsh := hshape ls rs rfl
    have hroot : root.val < challenges.length := by simpa only [Slice.len_val] using hsh.root_lt
    obtain ⟨result, hresult, hspec⟩ := spec_imp_exists
      (check_records_details left right challenges replies hsh)
    simp only [hresult, bind_tc_ok]
    cases result with
    | Err fault => obtain ⟨i, f⟩ := fault; intro depth h; cases h
    | Ok u =>
      cases u
      obtain ⟨hp, wire⟩ := hspec rfl
      obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec challenges root hroot)
      simp only [hc, bind_tc_ok, spec_ok]
      intro depth h
      cases h
      refine ⟨hroot, ⟨?_, by simpa [toGraph] using hroot⟩, by rw [hcv], ls, rs, wire⟩
      intro i hi
      have hi' : i < challenges.length := by simpa [toGraph] using hi
      simpa only [Checked, toGraph, List.getElem_map] using (hp i hi' hi').2.2

/-- The checker terminates on every input. Acceptance validates the denoted graph. -/
theorem check_parts_spec (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root : Std.Usize) :
    issy.bisimulation.check_parts left right challenges replies root ⦃ verdict =>
      ∀ depth, verdict = issy.bisimulation.Verdict.Apart depth →
        ∃ hroot : root.val < challenges.length,
          (toGraph challenges.val replies.val root).Valid (machine left.val) (machine right.val) ∧
          depth = challenges.val[root.val].depth ⦄ := by
  refine spec_mono (check_parts_details left right challenges replies root) ?_
  intro _ h depth ok
  obtain ⟨hr, valid, hd, _⟩ := h depth ok
  exact ⟨hr, valid, hd⟩

/-- Acceptance of the original slices recovers every strong wire obligation, including
the exact local depths, and returns the stored depth at the selected root. -/
theorem accepted_strongWire (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root depth : Std.Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right challenges replies root =
      ok (issy.bisimulation.Verdict.Apart depth)) :
    ∃ hr : root.val < challenges.length, depth = challenges.val[root.val].depth ∧
      ∃ ls rs, StrongWire left right challenges replies root ls rs := by
  have hs := check_parts_details left right challenges replies root
  unfold issy.bisimulation.spoiler_check_extraction_root at accepted
  rw [accepted, spec_ok] at hs
  obtain ⟨hr, _, hd, wire⟩ := hs depth rfl
  exact ⟨hr, hd, wire⟩

/-- The shipped entry point returns a non-bisimilarity proof at the accepted root. -/
theorem check_sound (left right : Slice Rel) (challenges : Slice Chal)
    (replies : Slice Std.Usize) (root depth : Std.Usize)
    (accepted : issy.bisimulation.spoiler_check_extraction_root left right challenges replies root =
      ok (issy.bisimulation.Verdict.Apart depth)) :
    ∃ hroot : root.val < challenges.length,
      ApartAt (machine left.val) (machine right.val) depth.val
        challenges.val[root.val].left.val challenges.val[root.val].right.val ∧
      ¬Bisimilar (machine left.val) (machine right.val)
        challenges.val[root.val].left.val challenges.val[root.val].right.val := by
  have hs := check_parts_spec left right challenges replies root
  unfold issy.bisimulation.spoiler_check_extraction_root at accepted
  rw [accepted, spec_ok] at hs
  obtain ⟨hroot, hv, hd⟩ := hs depth rfl
  refine ⟨hroot, ?_, ?_⟩
  · have h := hv.apartAt
    simpa [toGraph, toRecord, hd] using h
  · have h := hv.not_bisimilar
    simpa [toGraph, toRecord] using h


/-- info: 'Issy.Bisimulation.Native.mem_window' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.mem_window

/-- info: 'Issy.Bisimulation.Native.toGraph_records' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.toGraph_records

/-- info: 'Issy.Bisimulation.Native.toGraph_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.toGraph_length

/-- info: 'Issy.Bisimulation.Native.getElem_toGraph' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.getElem_toGraph

/-- info: 'Issy.Bisimulation.Native.usize_le_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.usize_le_iff

/-- info: 'Issy.Bisimulation.Native.usize_eq_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.usize_eq_iff

/-- info: 'Issy.Bisimulation.Native.testBit_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.testBit_two_pow

/-- info: 'Issy.Bisimulation.Native.same_states_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.same_states_loop_spec

/-- info: 'Issy.Bisimulation.Native.same_states_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.same_states_spec

/-- info: 'Issy.Bisimulation.Native.shape_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.shape_spec

/-- info: 'Issy.Bisimulation.Native.cite_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.cite_eq

/-- info: 'Issy.Bisimulation.Native.at'_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.at'_eq

/-- info: 'Issy.Bisimulation.Native.and_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.and_pow_eq_zero

/-- info: 'Issy.Bisimulation.Native.cited_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.cited_loop_spec

/-- info: 'Issy.Bisimulation.Native.cited_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.cited_spec

/-- info: 'Issy.Bisimulation.Native.checked_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.checked_of_cited

/-- info: 'Issy.Bisimulation.Native.check_record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.check_record_spec

/-- info: 'Issy.Bisimulation.Native.check_records_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.check_records_loop_spec

/-- info: 'Issy.Bisimulation.Native.check_records_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.check_records_spec

/-- info: 'Issy.Bisimulation.Native.check_parts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.check_parts_spec

/-- info: 'Issy.Bisimulation.Native.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.check_sound

/-- info: 'Issy.Bisimulation.Native.testBit_or_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.testBit_or_pow

/-- info: 'Issy.Bisimulation.Native.seenPrefix_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.seenPrefix_set

/-- info: 'Issy.Bisimulation.Native.accepted_strongWire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Native.accepted_strongWire

end Issy.Bisimulation.Native
