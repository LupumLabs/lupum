import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionMasks
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionSymmetry
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionBoard
import Minerva.Experiments.RunKoszul.PrescribedUnitLossDeletionSubmasks

/-!
# Certificate replay for deletion relaxations

A branch chooses a nonempty deletion inside an uncovered target. Its unions
with the current family are forced. The checker reconstructs the branches and
consumes a preorder trace of target choices. The name count, target lookup and
packing radix describe the certificate format.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion

variable {names targetSize radix : Nat} {targetAt : Nat → Option Nat}

private def pack (member : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if member n then pack member n ||| 2 ^ n else pack member n

private theorem testBit_pack (member : Nat → Bool) (bound index : Nat) :
    (pack member bound).testBit index = (decide (index < bound) && member index) := by
  induction bound with
  | zero => simp [pack]
  | succ bound ih =>
    rw [pack]
    by_cases equal : bound = index
    · subst index
      by_cases present : member bound = true <;> simp [present, ih]
    · have order : index < bound + 1 ↔ index < bound := by omega
      by_cases present : member bound = true <;> simp [present, ih, equal, order]

private def upperHalves (names position : Nat) : Nat :=
  let width := 2 ^ position
  (((2 ^ (2 ^ names) - 1) / (2 ^ width + 1)) <<< width)

/-- The closed-form axis bitboards agree with their bit-by-bit definition. -/
def UpperHalvesSpec (names : Nat) : Prop := ∀ j : Fin names,
  upperHalves names j.val = pack (fun index => index.testBit j.val) (2 ^ names)

instance (names : Nat) : Decidable (UpperHalvesSpec names) :=
  inferInstanceAs (Decidable (∀ j : Fin names,
    upperHalves names j.val = pack (fun index => index.testBit j.val) (2 ^ names)))

private theorem testBit_upperHalves (correct : UpperHalvesSpec names)
    {position : Nat} (small : position < names) (index : Nat) :
    (upperHalves names position).testBit index =
      (decide (index < 2 ^ names) && index.testBit position) := by
  rw [correct ⟨position, small⟩, testBit_pack]

private theorem or_pow_of_set {mask position : Nat} (set : mask.testBit position = true) :
    mask ||| 2 ^ position = mask := by
  apply Nat.eq_of_testBit_eq
  intro index
  by_cases eq : position = index
  · subst index
    simp [set]
  · simp [eq]

private theorem or_pow_of_clear {mask position : Nat} (clear : mask.testBit position = false) :
    mask ||| 2 ^ position = 2 ^ position + mask := by
  let q := mask / 2 ^ position
  let r := mask % 2 ^ position
  have h : mask = 2 ^ position * q + r := (Nat.div_add_mod mask _).symm
  have small : r < 2 ^ position := Nat.mod_lt _ (Nat.two_pow_pos _)
  have even : q % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at clear
    change q % 2 ≠ 1 at clear
    omega
  have next : q ||| 1 = q + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      have odd : (q + 1) % 2 = 1 := by omega
      simp [odd]
    | succ i =>
      rw [Nat.testBit_succ q, Nat.testBit_succ 1, Nat.testBit_succ (q + 1)]
      have same : (q + 1) / 2 = q / 2 := by omega
      simp [same]
  calc
    mask ||| 2 ^ position = (2 ^ position * q ||| r) ||| 2 ^ position := by
      rw [h, Nat.two_pow_add_eq_or_of_lt small]
    _ = (2 ^ position * q ||| 2 ^ position * 1) ||| r := by
      rw [Nat.mul_one, Nat.or_assoc, Nat.or_assoc, Nat.or_comm r]
    _ = 2 ^ position * (q ||| 1) ||| r := by
      have mulOr := Nat.bitwise_mul_two_pow (f := (· || ·)) (x := q) (y := 1) (n := position)
      change (q ||| 1) * 2 ^ position = (q * 2 ^ position ||| 1 * 2 ^ position) at mulOr
      rw [Nat.mul_comm _ q, Nat.mul_comm _ 1, Nat.mul_comm _ (q ||| 1), mulOr]
    _ = 2 ^ position + mask := by
      rw [next, ← Nat.two_pow_add_eq_or_of_lt small, h, Nat.mul_add, Nat.mul_one]
      omega

-- Pull back a set of masks along insertion of a single name.
private def forceAxis (names board position : Nat) : Nat :=
  let upper := board &&& upperHalves names position
  upper ||| (upper >>> (2 ^ position))

private theorem testBit_forceAxis (correct : UpperHalvesSpec names) (board : Nat)
    {position mask : Nat} (small : position < names) (bound : mask < 2 ^ names) :
    (forceAxis names board position).testBit mask = board.testBit (mask ||| 2 ^ position) := by
  have nextBit := Nat.testBit_two_pow_add_eq mask position
  simp only [forceAxis, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and,
    testBit_upperHalves correct small, nextBit, decide_eq_true bound, Bool.true_and]
  cases bit : mask.testBit position with
  | true => simp [or_pow_of_set bit]
  | false =>
    have addEq := or_pow_of_clear bit
    have nextBound : 2 ^ position + mask < 2 ^ names := addEq ▸
      Nat.or_lt_two_pow bound (Nat.pow_lt_pow_right (by decide) small)
    simp [addEq, nextBound]

private def cofactor (names board mask : Nat) : Nat → Nat
  | 0 => board
  | n + 1 =>
    if mask.testBit n then forceAxis names (cofactor names board mask n) n
    else cofactor names board mask n

private theorem prefix_succ (mask position : Nat) :
    mask % 2 ^ (position + 1) =
      if mask.testBit position then 2 ^ position ||| (mask % 2 ^ position) else mask % 2 ^ position := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases equal : position = i
  · subst i
    cases h : mask.testBit position <;> simp [h]
  · have order : i < position + 1 ↔ i < position := by omega
    cases mask.testBit position <;> simp [equal, order]

private theorem testBit_cofactor (correct : UpperHalvesSpec names) (board picked : Nat)
    {count mask : Nat} (small : count ≤ names) (bound : mask < 2 ^ names) :
    (cofactor names board picked count).testBit mask = board.testBit (mask ||| (picked % 2 ^ count)) := by
  induction count generalizing mask with
  | zero => simp [cofactor, Nat.mod_one]
  | succ count ih =>
    rw [cofactor, prefix_succ]
    split
    · have positionBound : count < names := by omega
      rw [testBit_forceAxis correct _ positionBound bound, ih (by omega), Nat.or_assoc]
      exact Nat.or_lt_two_pow bound (Nat.pow_lt_pow_right (by decide) positionBound)
    · exact ih (by omega) bound

private theorem allowed_of_member {weight : Fin names → ZMod 6} {deletion : Finset (Fin names) → Prop}
    (valid : Relaxation targetSize weight deletion) {mask : Nat} (bound : mask < 2 ^ names)
    (member : deletion (decodeMask mask)) : allowed weight mask = true := by
  by_cases empty : mask = 0
  · simp [allowed, empty]
  have nonempty : (decodeMask (names := names) mask).Nonempty := by
    obtain ⟨i, bit⟩ := Nat.exists_testBit_of_ne_zero empty
    have small : i < names := by
      by_contra! large
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
        (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) large))).symm.trans bit)
    exact ⟨⟨i, small⟩, by simp [decodeMask, bit]⟩
  simpa [allowed, empty] using valid.allowed member nonempty

-- Find the highest set bit of a bitboard in `names` interval halvings.
private def highestBit : Nat → Nat → Nat
  | 0, _ => 0
  | rounds + 1, board =>
    let width := 2 ^ rounds
    let upper := board >>> width
    if upper == 0 then highestBit rounds board else width + highestBit rounds upper

private theorem highestBit_eq {rounds board : Nat} (bound : board < 2 ^ (2 ^ rounds))
    (nonzero : board ≠ 0) : highestBit rounds board = board.log2 := by
  induction rounds generalizing board with
  | zero =>
    have one : board = 1 := by change board < 2 at bound; omega
    rw [one]
    decide
  | succ rounds ih =>
    let width := 2 ^ rounds
    let upper := board >>> width
    change (if upper == 0 then highestBit rounds board else width + highestBit rounds upper) = board.log2
    by_cases empty : upper = 0
    · rw [if_pos (by simpa using empty)]
      apply ih _ nonzero
      have noUpper : board / 2 ^ width = 0 := by simpa [upper, Nat.shiftRight_eq_div_pow] using empty
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp noUpper
    · rw [if_neg (by simpa using empty)]
      have doubled : 2 ^ (2 ^ (rounds + 1)) = 2 ^ width * 2 ^ width := by
        rw [show 2 ^ (rounds + 1) = width + width by rw [Nat.pow_succ, Nat.mul_two], Nat.pow_add]
      have upperBound : upper < 2 ^ width := by
        change (board >>> width) < 2 ^ width
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← doubled]
        exact bound
      rw [ih upperBound empty]
      symm
      apply (Nat.log2_eq_iff nonzero).mpr
      constructor
      · rw [Nat.add_comm width, Nat.pow_add, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
          ← Nat.shiftRight_eq_div_pow]
        exact Nat.log2_self_le empty
      · rw [Nat.add_assoc, Nat.add_comm width, Nat.pow_add,
          ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.shiftRight_eq_div_pow]
        exact Nat.lt_log2_self

private def descendingBits (names : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, board =>
    if board == 0 then []
    else
      let high := highestBit names board
      high :: descendingBits names fuel (board ^^^ 2 ^ high)

private theorem below_cleared_highest {board : Nat} (nonzero : board ≠ 0) :
    board ^^^ 2 ^ board.log2 < 2 ^ board.log2 := by
  apply Nat.lt_pow_two_of_testBit
  intro index atLeast
  by_cases equal : board.log2 = index
  · subst index
    simp [Nat.testBit_log2 nonzero]
  · have tooBig : board < 2 ^ index := Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    simp [equal, Nat.testBit_lt_two_pow tooBig]

private theorem mem_descendingBits {fuel board mask : Nat} (capacity : fuel ≤ 2 ^ names)
    (bound : board < 2 ^ fuel)
    (found : board.testBit mask = true) : mask ∈ descendingBits names fuel board := by
  induction fuel generalizing board with
  | zero =>
    have zero : board = 0 := by simp at bound; omega
    simp [zero] at found
  | succ fuel ih =>
    have nonzero : board ≠ 0 := by rintro rfl; simp at found
    have size : board < 2 ^ (2 ^ names) := bound.trans_le (Nat.pow_le_pow_right (by decide) capacity)
    rw [descendingBits]
    simp only [nonzero, beq_iff_eq, if_false, List.mem_cons, highestBit_eq size nonzero]
    by_cases equal : mask = board.log2
    · exact Or.inl equal
    · right
      have highest : board.log2 ≤ fuel := Nat.le_of_lt_succ ((Nat.log2_lt nonzero).2 bound)
      exact ih (by omega) ((below_cleared_highest nonzero).trans_le (Nat.pow_le_pow_right (by decide) highest))
        (by simp [found, Ne.symm equal])

private def candidateBits (names board target : Nat) : Nat :=
  (board &&& nonemptySubmaskBoard names target) &&& (2 ^ (2 ^ names) - 1)

-- Reverse the enumeration to match the trace's ascending branch order.
private def candidates (names board target : Nat) : List Nat :=
  (descendingBits names (2 ^ names) (candidateBits names board target)).reverse

private def symmetricPairs (weight : Fin names → ZMod 6) (picked : List Nat) (target : Nat) :
    List (Fin names × Fin names) :=
  (List.finRange names).flatMap fun i => ((List.finRange names).filter fun j =>
    decide (i < j) && weight i == weight j && target.testBit i.val && target.testBit j.val &&
      picked.all (fun mask => mask.testBit i.val == mask.testBit j.val)).map (i, ·)

private def viable (weight : Fin names → ZMod 6) (picked : List Nat) (board target : Nat) : List Nat :=
  let pairs := symmetricPairs weight picked target
  (candidates names board target).filter fun mask =>
    pairs.all (fun (i, j) => !mask.testBit j.val || mask.testBit i.val)

private def extend (names board mask : Nat) : Nat :=
  board &&& cofactor names board mask names

private def uncovered (family : List Nat) (target : Nat) : Bool :=
  !(family.any fun mask => mask != 0 && mask &&& target == mask)

/-- Each chunk holds little-endian target indices with a leading digit of one. -/
abbrev Trace := List Nat

/-- A pending branch records its chosen deletions and its remaining viable masks. -/
structure ReplayState where
  picked : List Nat
  board : Nat
  deriving DecidableEq

private def splitTarget (targetAt : Nat → Option Nat) (weight : Fin names → ZMod 6)
    (state : ReplayState) (index : Nat) :
    Option (List ReplayState) := do
  let target ← targetAt index
  if uncovered state.picked target then
    some ((viable weight state.picked state.board target).map fun mask =>
      ⟨mask :: state.picked, extend names state.board mask⟩)
  else none

private def replayDigits (targetAt : Nat → Option Nat) (radix : Nat)
    (weight : Fin names → ZMod 6) : Nat → Nat → List ReplayState → Option (List ReplayState)
  | 0, encoded, pending => if encoded == 1 then some pending else none
  | fuel + 1, encoded, pending =>
    if encoded == 1 then some pending
    else if encoded < radix then none
    else match pending with
      | [] => none
      | node :: todo => do
        let children ← splitTarget targetAt weight node (encoded % radix)
        replayDigits targetAt radix weight fuel (encoded / radix) (children ++ todo)

/-- Replay one nonempty chunk of at most 256 decisions in radix at least two. -/
def replayChunk (targetAt : Nat → Option Nat) (radix : Nat) (weight : Fin names → ZMod 6)
    (pending : List ReplayState) (encoded : Nat) : Option (List ReplayState) :=
  if radix < 2 ∨ encoded < radix then none
  else replayDigits targetAt radix weight 256 encoded pending

example : replayChunk (names := 1) (fun _ => some 0) 0 (fun _ => 0) [⟨[], 1⟩] 1 = none :=
  rfl

example : replayChunk (names := 1) (fun _ => some 0) 1 (fun _ => 0) [⟨[], 1⟩] 1 = none :=
  rfl

/-- The initial stack contains the unconstrained root branch. -/
def replayStart (weight : Fin names → ZMod 6) : List ReplayState :=
  [⟨[], allowedBoard weight⟩]

private theorem mem_candidates {mask board target : Nat} (nonzero : mask ≠ 0)
    (bound : mask < 2 ^ names) (subset : mask &&& target = mask) (present : board.testBit mask = true) :
    mask ∈ candidates names board target := by
  apply List.mem_reverse.mpr
  apply mem_descendingBits (by rfl) (Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) (by decide)))
  rw [Nat.testBit_and, Nat.testBit_and, present,
    nonemptySubmaskBoard_mem nonzero bound subset, Nat.testBit_two_pow_sub_one, decide_eq_true bound]
  rfl

-- Every deletion remains in the board for any candidate family extending the picked masks.
private def BoardValid (targetSize : Nat) (weight : Fin names → ZMod 6)
    (picked : List Nat) (board : Nat) : Prop :=
  ∀ ⦃deletion : Finset (Fin names) → Prop⦄, Relaxation targetSize weight deletion →
    (∀ mask ∈ picked, deletion (decodeMask mask)) →
    ∀ ⦃mask⦄, mask < 2 ^ names → deletion (decodeMask mask) → board.testBit mask = true

private theorem board_start (weight : Fin names → ZMod 6) :
    BoardValid targetSize weight [] (allowedBoard weight) := by
  intro deletion valid _ mask bound member
  rw [allowedBoard_spec weight bound]
  exact allowed_of_member valid bound member

private theorem board_extend (correct : UpperHalvesSpec names) {weight : Fin names → ZMod 6}
    {picked : List Nat} {board mask : Nat}
    (current : BoardValid targetSize weight picked board) (bound : mask < 2 ^ names) :
    BoardValid targetSize weight (mask :: picked) (extend names board mask) := by
  intro deletion valid known candidate candidateBound member
  have old : ∀ mask ∈ picked, deletion (decodeMask mask) :=
    fun other present => known other (List.mem_cons_of_mem _ present)
  have added := known mask (List.mem_cons_self ..)
  have unionMember : deletion (decodeMask (candidate ||| mask)) :=
    decode_union candidate mask ▸ valid.union member added
  have unionBit := current valid old (Nat.or_lt_two_pow candidateBound bound) unionMember
  rw [extend, Nat.testBit_and, testBit_cofactor correct board mask le_rfl candidateBound,
    Nat.mod_eq_of_lt bound, current valid old candidateBound member, unionBit]
  rfl

private theorem symmetry_filter {weight : Fin names → ZMod 6} {picked : List Nat} {target : Nat}
    {D : Finset (Fin names)}
    (canonical : ∀ i j : Fin names, i < j → weight i = weight j → i ∈ decodeMask target →
      j ∈ decodeMask target → (∀ E ∈ picked.map decodeMask, i ∈ E ↔ j ∈ E) → j ∈ D → i ∈ D) :
    (symmetricPairs weight picked target).all (fun (i, j) =>
      !(encodeMask D).testBit j.val || (encodeMask D).testBit i.val) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i, j⟩ pair
  obtain ⟨first, _, found⟩ := List.mem_flatMap.mp pair
  obtain ⟨second, compatible, same⟩ := List.mem_map.mp found
  simp only [Prod.mk.injEq] at same
  obtain ⟨sameFirst, sameSecond⟩ := same
  subst first
  subst second
  have properties := (List.mem_filter.mp compatible).2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at properties
  obtain ⟨⟨⟨⟨order, sameWeight⟩, inTargetI⟩, inTargetJ⟩, samePicked⟩ := properties
  have sameMem : ∀ E ∈ picked.map decodeMask, i ∈ E ↔ j ∈ E := by
    intro E present
    obtain ⟨mask, member, rfl⟩ := List.mem_map.mp present
    simp [decodeMask, samePicked mask member]
  by_cases inD : (encodeMask D).testBit j.val = true
  · have jMember : j ∈ D := by
      rw [← decode_encode D]
      simpa [decodeMask] using inD
    have iMember := canonical i j order sameWeight (by simpa [decodeMask] using inTargetI)
      (by simpa [decodeMask] using inTargetJ) sameMem jMember
    have iBit : (encodeMask D).testBit i.val = true := by
      rw [← decode_encode D] at iMember
      simpa [decodeMask] using iMember
    simp [iBit]
  · simp [Bool.eq_false_iff.mpr inD]

private def HasCompletion (targetSize : Nat) (weight : Fin names → ZMod 6)
    (state : ReplayState) : Prop :=
  BoardValid targetSize weight state.picked state.board ∧
    ∃ deletion, Relaxation targetSize weight deletion ∧ ∀ mask ∈ state.picked, deletion (decodeMask mask)

private theorem split_preserves_completion (correct : UpperHalvesSpec names)
    (targetValid : ∀ ⦃index mask⦄, targetAt index = some mask →
      (decodeMask (names := names) mask).card = targetSize)
    {weight : Fin names → ZMod 6} {state : ReplayState}
    {index : Nat} {children : List ReplayState} (found : splitTarget targetAt weight state index = some children)
    (prior : HasCompletion targetSize weight state) : ∃ child ∈ children, HasCompletion targetSize weight child := by
  obtain ⟨current, deletion, valid, known⟩ := prior
  obtain ⟨picked, board⟩ := state
  cases targetFound : targetAt index with
  | none => simp [splitTarget, targetFound] at found
  | some target =>
    by_cases openTarget : uncovered picked target = true
    · simp [splitTarget, targetFound, openTarget] at found
      have knownSets : ∀ E ∈ picked.map decodeMask, deletion E := by
        intro E present
        obtain ⟨mask, old, rfl⟩ := List.mem_map.mp present
        exact known _ old
      obtain ⟨completion, validCompletion, completionSets, D, inTarget, nonempty, member, canonical⟩ :=
        exists_canonical_hit valid (picked.map decodeMask) knownSets (decodeMask target) (targetValid targetFound)
      have completionMasks : ∀ mask ∈ picked, completion (decodeMask mask) :=
        fun mask old => completionSets _ (List.mem_map_of_mem old)
      let mask := encodeMask D
      have bound : mask < 2 ^ names := encode_lt D
      have memberMask : completion (decodeMask mask) := by simpa [mask, decode_encode] using member
      have nonzero : mask ≠ 0 := by
        intro zero
        have empty := decode_encode D
        rw [← show mask = encodeMask D from rfl, zero, decode_zero] at empty
        exact nonempty.ne_empty empty.symm
      have submask : mask &&& target = mask :=
        and_eq_of_decode_subset bound (by simpa [mask, decode_encode] using inTarget)
      have branch : mask ∈ viable weight picked board target := by
        apply List.mem_filter.mpr
        exact ⟨mem_candidates nonzero bound submask (current validCompletion completionMasks bound memberMask),
          symmetry_filter canonical⟩
      refine ⟨⟨mask :: picked, extend names board mask⟩, ?_, board_extend correct current bound, completion, validCompletion, ?_⟩
      · rw [← found]
        exact List.mem_map_of_mem branch
      · intro extended present
        rcases List.mem_cons.mp present with rfl | old
        · exact memberMask
        · exact completionMasks _ old
    · simp [splitTarget, targetFound, openTarget] at found

private theorem replayDigits_preserves_completion (correct : UpperHalvesSpec names)
    (targetValid : ∀ ⦃index mask⦄, targetAt index = some mask →
      (decodeMask (names := names) mask).card = targetSize)
    {weight : Fin names → ZMod 6} {fuel encoded : Nat}
    {pending result : List ReplayState} (read : replayDigits targetAt radix weight fuel encoded pending = some result)
    (prior : ∃ state ∈ pending, HasCompletion targetSize weight state) :
    ∃ state ∈ result, HasCompletion targetSize weight state := by
  induction fuel generalizing pending result encoded with
  | zero =>
    by_cases done : encoded = 1 <;> simp [replayDigits, done] at read
    exact read ▸ prior
  | succ fuel ih =>
    by_cases done : encoded = 1
    · simp [replayDigits, done] at read
      exact read ▸ prior
    · by_cases small : encoded < radix
      · simp [replayDigits, done, small] at read
      · cases pending with
        | nil => simp at prior
        | cons node todo =>
          cases split : splitTarget targetAt weight node (encoded % radix) with
          | none => simp [replayDigits, done, small, split] at read
          | some children =>
            apply ih (by simpa [replayDigits, done, small, split] using read)
            obtain ⟨state, present, completion⟩ := prior
            rcases List.mem_cons.mp present with rfl | later
            · obtain ⟨child, childIn, childCompletion⟩ :=
                split_preserves_completion correct targetValid split completion
              exact ⟨child, List.mem_append_left _ childIn, childCompletion⟩
            · exact ⟨state, List.mem_append_right _ later, completion⟩

private theorem replay_preserves_completion (correct : UpperHalvesSpec names)
    (targetValid : ∀ ⦃index mask⦄, targetAt index = some mask →
      (decodeMask (names := names) mask).card = targetSize)
    {weight : Fin names → ZMod 6} {trace : Trace}
    {pending result : List ReplayState} (read : trace.foldlM (replayChunk targetAt radix weight) pending = some result)
    (prior : ∃ state ∈ pending, HasCompletion targetSize weight state) :
    ∃ state ∈ result, HasCompletion targetSize weight state := by
  induction trace generalizing pending with
  | nil =>
    simp at read
    exact read ▸ prior
  | cons encoded trace ih =>
    simp only [List.foldlM_cons] at read
    cases chunk : replayChunk targetAt radix weight pending encoded with
    | none => simp [chunk] at read
    | some next =>
      apply ih (by simpa [chunk] using read)
      unfold replayChunk at chunk
      split at chunk
      · cases chunk
      · exact replayDigits_preserves_completion correct targetValid chunk prior

/-- Check for an empty final stack. `check_sound` requires `UpperHalvesSpec` and that every mask from `targetAt` decode to the intended target size. -/
def check (targetAt : Nat → Option Nat) (radix : Nat) (weight : Fin names → ZMod 6)
    (trace : Trace) : Bool :=
  match trace.foldlM (replayChunk targetAt radix weight) (replayStart weight) with
  | some [] => true
  | _ => false

/-- Equality proofs of individual replay transitions can be composed before checking a trace. -/
theorem check_of_finished_replay {weight : Fin names → ZMod 6} {trace : Trace}
    (accepted : trace.foldlM (replayChunk targetAt radix weight) (replayStart weight) = some []) :
    check targetAt radix weight trace = true := by simp [check, accepted]

/-- A certificate accepted by `check` excludes every family satisfying the relaxation. -/
theorem check_sound (correct : UpperHalvesSpec names)
    (targetValid : ∀ ⦃index mask⦄, targetAt index = some mask →
      (decodeMask (names := names) mask).card = targetSize)
    {weight : Fin names → ZMod 6} {trace : Trace}
    (accepted : check targetAt radix weight trace = true) {deletion : Finset (Fin names) → Prop}
    (valid : Relaxation targetSize weight deletion) : False := by
  unfold check at accepted
  split at accepted
  · have start : ∃ state ∈ replayStart weight, HasCompletion targetSize weight state :=
      ⟨_, List.mem_cons_self .., board_start weight, deletion, valid, by simp⟩
    have impossible := replay_preserves_completion correct targetValid (by assumption) start
    simp at impossible
  · simp at accepted

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Deletion
