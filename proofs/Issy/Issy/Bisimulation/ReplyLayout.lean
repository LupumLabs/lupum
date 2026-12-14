import Issy.Bisimulation.Native

/-! A disjoint wire layout for the replies of an abstract spoiler graph. -/

namespace Issy.Bisimulation.Wire

open Aeneas Aeneas.Std MinervaOrder.Spine
open Native (Chal)

abbrev Graph := SpoilerGraph ℕ ℕ ℕ
abbrev Row := Record ℕ ℕ ℕ

def flatReplies (rows : List Row) : List ℕ := rows.flatMap Record.replies

def replyStart (rows : List Row) (i : ℕ) : ℕ := (flatReplies (rows.take i)).length

private def offsets (rows : List Row) : Array ℕ :=
  (rows.scanl (fun start r => start + r.replies.length) 0).toArray

private theorem offsetInRange (rows : List Row) {i : ℕ} (hi : i < rows.length) :
    i < (offsets rows).size := by
  simp only [offsets, List.size_toArray, List.length_scanl]
  omega

private theorem foldReplyLengths (rows : List Row) (start : ℕ) :
    rows.foldl (fun n r => n + r.replies.length) start = start + (flatReplies rows).length := by
  induction rows generalizing start with
  | nil => simp [flatReplies]
  | cons r tail ih => simp [flatReplies, ih, Nat.add_assoc]

private theorem offset_eq (rows : List Row) {i : ℕ} (hi : i < rows.length) :
    (offsets rows)[i]'(offsetInRange rows hi) = replyStart rows i := by
  simp [offsets, replyStart, List.getElem_scanl, foldReplyLengths]

private theorem flatReplies_split (rows : List Row) {i : ℕ} (hi : i < rows.length) :
    flatReplies rows =
      flatReplies (rows.take i) ++ rows[i].replies ++ flatReplies (rows.drop (i + 1)) := by
  calc
    flatReplies rows = flatReplies (rows.take i ++ rows.drop i) :=
      congrArg flatReplies (List.take_append_drop i rows).symm
    _ = _ := by
      unfold flatReplies
      rw [List.flatMap_append, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]

private theorem replyWindow (rows : List Row) {i : ℕ} (hi : i < rows.length) :
    ((flatReplies rows).drop (replyStart rows i)).take rows[i].replies.length =
      rows[i].replies := by
  rw [flatReplies_split rows hi]
  simp [replyStart, List.append_assoc]

theorem replyEnd_le (rows : List Row) {i : ℕ} (hi : i < rows.length) :
    replyStart rows i + rows[i].replies.length ≤ (flatReplies rows).length := by
  have eq := congrArg List.length (flatReplies_split rows hi)
  simp only [List.length_append, replyStart] at *
  omega

def label : Challenge ℕ ℕ ℕ → ℕ
  | .left a _ | .right a _ => a

def target : Challenge ℕ ℕ ℕ → ℕ
  | .left _ p | .right _ p => p

def fromLeft : Challenge ℕ ℕ ℕ → Bool
  | .left .. => true
  | .right .. => false

/-- Fit is checked against the flat layout before constructing machine words. -/
structure Fits (G : Graph) : Prop where
  records : G.records.length ≤ Usize.max
  replies : (flatReplies G.records).length ≤ Usize.max
  root : G.root ≤ Usize.max
  address : ∀ r ∈ G.records, r.left ≤ Usize.max ∧ r.right ≤ Usize.max ∧
    label r.challenge ≤ Usize.max ∧ target r.challenge ≤ Usize.max ∧ r.depth ≤ Usize.max
  citation : ∀ j ∈ flatReplies G.records, j ≤ Usize.max

private def word (n : ℕ) (fits : n ≤ Usize.max) : Usize :=
  Usize.ofNatCore n (by scalar_tac)

@[simp] private theorem word_val (n : ℕ) (fits : n ≤ Usize.max) : (word n fits).val = n := by
  simp [word]

private def challengeAt {G : Graph} (fits : Fits G) (i : Fin G.records.length)
    (r : Row) (rowEq : r = G.records[i.val]) (start : ℕ)
    (offsetEq : start = replyStart G.records i.val) : Chal :=
  have addr := fits.address r (rowEq ▸ List.getElem_mem i.isLt)
  have span : start + r.replies.length ≤ Usize.max := by
    rw [offsetEq, rowEq]
    exact (replyEnd_le G.records i.isLt).trans fits.replies
  ⟨word r.left addr.1, word r.right addr.2.1, word (label r.challenge) addr.2.2.1,
    fromLeft r.challenge, word (target r.challenge) addr.2.2.2.1,
    word start (by omega), word r.replies.length (by omega),
    word r.depth addr.2.2.2.2⟩

def challenge {G : Graph} (fits : Fits G) (i : Fin G.records.length) : Chal :=
  challengeAt fits i G.records[i.val] rfl (replyStart G.records i.val) rfl

private theorem challengeAt_eq {G : Graph} (fits : Fits G) (i : Fin G.records.length)
    (r : Row) (rowEq : r = G.records[i.val]) (start : ℕ)
    (offsetEq : start = replyStart G.records i.val) :
    challengeAt fits i r rowEq start offsetEq = challenge fits i := by
  subst r
  subst start
  rfl

/-- Serialize every row using precomputed arrays of records and reply starts. -/
def challenges {G : Graph} (fits : Fits G) : Slice Chal :=
  let rows := G.records.toArray
  let starts := offsets G.records
  ⟨List.ofFn (fun i : Fin G.records.length =>
      challengeAt fits i (rows[i.val]'(by simp [rows]))
        (by simp [rows]) (starts[i.val]'(offsetInRange G.records i.isLt))
        (offset_eq G.records i.isLt)), by simpa using fits.records⟩

def replyBuffer {G : Graph} (fits : Fits G) : Slice Usize :=
  ⟨(flatReplies G.records).pmap word fits.citation, by simpa using fits.replies⟩

def root {G : Graph} (fits : Fits G) : Usize := word G.root fits.root

@[simp] theorem root_val {G : Graph} (fits : Fits G) : (root fits).val = G.root :=
  word_val _ _

@[simp] theorem challenges_length {G : Graph} (fits : Fits G) :
    (challenges fits).length = G.records.length := List.length_ofFn

@[simp] theorem replies_length {G : Graph} (fits : Fits G) :
    (replyBuffer fits).length = (flatReplies G.records).length := by simp [replyBuffer]

@[simp] theorem get_challenges {G : Graph} (fits : Fits G) {i : ℕ}
    (hi : i < (challenges fits).length) :
    (challenges fits).val[i] = challenge fits ⟨i, by simpa using hi⟩ := by
  simp only [challenges, List.getElem_ofFn, challengeAt_eq]

theorem challenge_fields {G : Graph} (fits : Fits G) (i : Fin G.records.length) :
    let c := challenge fits i
    let r := G.records[i.val]
    c.left.val = r.left ∧ c.right.val = r.right ∧ c.label.val = label r.challenge ∧
    c.from_left = fromLeft r.challenge ∧ c.target.val = target r.challenge ∧
    c.replies_start.val = replyStart G.records i.val ∧ c.replies_len.val = r.replies.length ∧
    c.depth.val = r.depth := by
  simp [challenge, challengeAt]

private theorem get_replies {G : Graph} (fits : Fits G) {i : ℕ}
    (hi : i < (replyBuffer fits).length) :
    ((replyBuffer fits).val[i]).val = (flatReplies G.records)[i]'(by simpa using hi) := by
  simp [replyBuffer, List.getElem_pmap]

private theorem replies_val {G : Graph} (fits : Fits G) :
    (replyBuffer fits).val.map (·.val) = flatReplies G.records := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map]
    exact get_replies fits (by simpa using hi')

theorem window_eq {G : Graph} (fits : Fits G) (i : Fin G.records.length) :
    Native.window (replyBuffer fits).val (challenge fits i) = G.records[i.val].replies := by
  unfold Native.window
  obtain ⟨_, _, _, _, _, start, count, _⟩ := challenge_fields fits i
  rw [start, count, List.map_take, List.map_drop, replies_val]
  exact replyWindow G.records i.isLt

theorem cite_eq {G : Graph} (fits : Fits G) (i : Fin G.records.length) {k : ℕ}
    (hk : k < G.records[i.val].replies.length) :
    Native.cite (replyBuffer fits).val (challenge fits i) k = G.records[i.val].replies[k] := by
  obtain ⟨_, _, _, _, _, start, count, _⟩ := challenge_fields fits i
  have safe : (challenge fits i).replies_start.val + k < (replyBuffer fits).length := by
    rw [start, replies_length]
    have := replyEnd_le G.records i.isLt
    omega
  have equal := congrArg (fun words : List ℕ => words[k]?) (window_eq fits i)
  rw [Native.cite_eq safe]
  unfold Native.window at equal
  rw [List.getElem?_map, List.getElem?_take_of_lt (by simpa [count] using hk),
    List.getElem?_drop, List.getElem?_eq_getElem safe, List.getElem?_eq_getElem hk] at equal
  exact Option.some.inj equal

private theorem record_eq {G : Graph} (fits : Fits G) (i : Fin G.records.length) :
    Native.toRecord (replyBuffer fits).val (challenge fits i) = G.records[i.val] := by
  obtain ⟨left, right, call, side, dest, _, _, depth⟩ := challenge_fields fits i
  unfold Native.toRecord
  simp only [left, right, call, side, dest, depth, window_eq]
  cases h : G.records[i.val] with
  | mk left right call replies depth => cases call <;> rfl

theorem graph_eq {G : Graph} (fits : Fits G) :
    Native.toGraph (challenges fits).val (replyBuffer fits).val (root fits) = G := by
  have records : (challenges fits).val.map (Native.toRecord (replyBuffer fits).val) =
      G.records := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      rw [List.getElem_map, get_challenges, record_eq]
  cases G
  simp [Native.toGraph, records]

end Issy.Bisimulation.Wire

/-- info: 'Issy.Bisimulation.Wire.replyEnd_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.replyEnd_le

/-- info: 'Issy.Bisimulation.Wire.root_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.root_val

/-- info: 'Issy.Bisimulation.Wire.challenges_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.challenges_length

/-- info: 'Issy.Bisimulation.Wire.replies_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.replies_length

/-- info: 'Issy.Bisimulation.Wire.get_challenges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.get_challenges

/-- info: 'Issy.Bisimulation.Wire.challenge_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.challenge_fields

/-- info: 'Issy.Bisimulation.Wire.window_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.window_eq

/-- info: 'Issy.Bisimulation.Wire.cite_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.cite_eq

/-- info: 'Issy.Bisimulation.Wire.graph_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Wire.graph_eq
