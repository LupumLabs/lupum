import MinervaOrder.ThresholdCertificates

/-!
# Checked concrete boundary blocks

Counts are validated against the next cut derived from the original program.
Evaluation uses bounded-box arithmetic without expanding repeated unit words.
The expansion occurs only in the semantic soundness theorem.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

/-- An unchecked claimed boundary crossing. Zero and incorrect counts are rejected. -/
structure BoundaryBlock (ι : Type*) where
  action : ι
  count : ℕ
  deriving DecidableEq

def expandBlocks {ι : Type*} (blocks : List (BoundaryBlock ι)) : List ι :=
  blocks.flatMap fun b => List.replicate b.count b.action

abbrev BlockFork (ι : Type*) := NormalForm.ForkWords (BoundaryBlock ι)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}

namespace Program

def applyBlock (P : Program h) (x : Box h) (block : BoundaryBlock ι) : Option (Box h) :=
  if hen : Enabled P.net x block.action then
    let boundary := (P.partition block.action).next (x.1 block.action) hen.lt_height
    if block.count = boundary - x.1 block.action then
      some (put x block.action boundary ((P.partition block.action).next_le_cap hen.lt_height))
    else none
  else none

theorem applyBlock_sound (P : Program h) {x y : Box h} {block : BoundaryBlock ι}
    (hr : P.applyBlock x block = some y) :
    0 < block.count ∧ stepWord (unit P.net) (List.replicate block.count block.action) x = y := by
  unfold applyBlock at hr
  split at hr
  next hen =>
    dsimp only at hr
    split at hr
    next hc =>
      have hy := Option.some.inj hr
      rw [hc]
      exact ⟨P.boundary_count_positive x block.action hen, (P.boundary_word x block.action hen).trans hy⟩
    next => contradiction
  next => contradiction

def runBlocks (P : Program h) : List (BoundaryBlock ι) → Box h → Option (Box h)
  | [], x => some x
  | block :: rest, x => (P.applyBlock x block).bind (P.runBlocks rest)

theorem runBlocks_sound (P : Program h) {blocks : List (BoundaryBlock ι)} {x y : Box h}
    (hr : P.runBlocks blocks x = some y) : stepWord (unit P.net) (expandBlocks blocks) x = y := by
  induction blocks generalizing x with
  | nil => exact Option.some.inj hr
  | cons block rest ih =>
    cases hb : P.applyBlock x block with
    | none => simp [runBlocks, hb] at hr
    | some t =>
      have ht : P.runBlocks rest t = some y := by simpa [runBlocks, hb] using hr
      change stepWord (unit P.net) (List.replicate block.count block.action ++ expandBlocks rest) x = y
      rw [stepWord_append, (P.applyBlock_sound hb).2]
      exact ih ht

/-- Terminality and endpoint inequality are recomputed in the original state space. -/
def checkBlockFork (P : Program h) (s : Box h) (w : BlockFork ι) : Bool :=
  match P.runBlocks w.left s, P.runBlocks w.right s with
  | some p, some q => decide (CommonFixed (unit P.net) p ∧ CommonFixed (unit P.net) q ∧ p ≠ q)
  | _, _ => false

theorem checkBlockFork_sound (P : Program h) {s : Box h} {w : BlockFork ι}
    (hw : P.checkBlockFork s w = true) : Fork P.net s := by
  unfold checkBlockFork at hw
  split at hw
  next p q hp hq =>
    have ht := of_decide_eq_true hw
    exact ⟨p, q, ⟨_, P.runBlocks_sound hp⟩, ⟨_, P.runBlocks_sound hq⟩,
      (commonFixed_unit_iff P.net_inflationary p).mp ht.1,
      (commonFixed_unit_iff P.net_inflationary q).mp ht.2.1, ht.2.2⟩
  next => contradiction

theorem checkBlockFork_not_confluent (P : Program h) {s : Box h} {w : BlockFork ι}
    (hw : P.checkBlockFork s w = true) : ¬ConfluentFrom P.net s :=
  fun hc => (P.confluentFrom_iff_not_fork s).mp hc (P.checkBlockFork_sound hw)

/-- Quotient stutters emit no block; changing actions retain the exact source values. -/
def liftBlocks (P : Program h) : List ι → Box h → List (BoundaryBlock ι)
  | [], _ => []
  | i :: rest, x =>
    if hen : Enabled P.net x i then
      let boundary := (P.partition i).next (x.1 i) hen.lt_height
      let y := put x i boundary ((P.partition i).next_le_cap hen.lt_height)
      ⟨i, boundary - x.1 i⟩ :: P.liftBlocks rest y
    else P.liftBlocks rest x

theorem liftBlocks_length (P : Program h) (word : List ι) (s : Box h) :
    (P.liftBlocks word s).length ≤ word.length := by
  induction word generalizing s with
  | nil => simp [liftBlocks]
  | cons i rest ih =>
    simp only [liftBlocks]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact (ih s).trans (Nat.le_succ _)

theorem liftBlocks_correct (P : Program h) (word : List ι) (s : Box h) :
    ∃ t, P.runBlocks (P.liftBlocks word s) s = some t ∧
      P.project t = stepWord (unit P.quotient.net) word (P.project s) := by
  induction word generalizing s with
  | nil => exact ⟨s, rfl, rfl⟩
  | cons i rest ih =>
    by_cases hen : Enabled P.net s i
    · let boundary := (P.partition i).next (s.1 i) hen.lt_height
      let y := put s i boundary ((P.partition i).next_le_cap hen.lt_height)
      obtain ⟨t, ht, hp⟩ := ih y
      refine ⟨t, ?_, ?_⟩
      · rw [liftBlocks, dif_pos hen, runBlocks]
        have hb : P.applyBlock s ⟨i, boundary - s.1 i⟩ = some y := by
          simp only [applyBlock, dif_pos hen, boundary, y, ite_true]
        change (P.applyBlock s ⟨i, boundary - s.1 i⟩).bind _ = some t
        rw [hb]
        exact ht
      · rw [stepWord_cons, ← P.project_boundary s i hen]
        exact hp
    · obtain ⟨t, ht, hp⟩ := ih s
      refine ⟨t, ?_, ?_⟩
      · rw [liftBlocks, dif_neg hen]
        exact ht
      · rw [stepWord_cons, unit_of_not_enabled (fun he => hen ((P.enabled_project s i).mp he))]
        exact hp

def liftBlockFork (P : Program h) (s : Box h) (w : NormalForm.ForkWords ι) : BlockFork ι :=
  ⟨P.liftBlocks w.left s, P.liftBlocks w.right s⟩

theorem check_liftBlockFork (P : Program h) (s : Box h) (w : NormalForm.ForkWords ι)
    (hw : w.check (unit P.quotient.net) (P.project s) = true) :
    P.checkBlockFork s (P.liftBlockFork s w) = true := by
  have hv := (NormalForm.ForkWords.check_iff _ _ _).mp hw
  obtain ⟨p, hp, hpp⟩ := P.liftBlocks_correct w.left s
  obtain ⟨q, hq, hpq⟩ := P.liftBlocks_correct w.right s
  have hfp : CommonFixed (unit P.net) p := (P.fixed_project p).mp (hpp.symm ▸ hv.1)
  have hfq : CommonFixed (unit P.net) q := (P.fixed_project q).mp (hpq.symm ▸ hv.2.1)
  have hne : p ≠ q := fun he => hv.2.2 (hpp.symm.trans ((congrArg P.project he).trans hpq))
  simp only [checkBlockFork, liftBlockFork, hp, hq, decide_eq_true_eq]
  exact ⟨hfp, hfq, hne⟩

/-- Boundary amplification makes this restricted concrete evidence format complete. -/
theorem exists_checkedBlockFork_iff (P : Program h) (s : Box h) :
    (∃ w : BlockFork ι, P.checkBlockFork s w = true) ↔ ¬ConfluentFrom P.net s := by
  constructor
  · rintro ⟨w, hw⟩
    exact P.checkBlockFork_not_confluent hw
  · intro hn
    have hf : Fork P.net s := by
      by_contra hnf
      exact hn ((P.confluentFrom_iff_not_fork s).mpr hnf)
    obtain ⟨p, q, ⟨v, hv⟩, ⟨w, hw⟩, hfp, hfq, hne⟩ := P.project_fork hf
    let fork : NormalForm.ForkWords ι := ⟨v, w⟩
    have hc : fork.check (unit P.quotient.net) (P.project s) = true := by
      apply (NormalForm.ForkWords.check_iff _ _ _).mpr
      change CommonFixed _ (stepWord _ v _) ∧ CommonFixed _ (stepWord _ w _) ∧ _
      rw [hv, hw]
      exact ⟨(commonFixed_unit_iff P.quotient.net_inflationary p).mpr hfp,
        (commonFixed_unit_iff P.quotient.net_inflationary q).mpr hfq, hne⟩
    exact ⟨P.liftBlockFork s fork, P.check_liftBlockFork s fork hc⟩

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Program.applyBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.applyBlock_sound

/-- info: 'MinervaOrder.Threshold.Program.runBlocks_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.runBlocks_sound

/-- info: 'MinervaOrder.Threshold.Program.checkBlockFork_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.checkBlockFork_sound

/-- info: 'MinervaOrder.Threshold.Program.checkBlockFork_not_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.checkBlockFork_not_confluent

/-- info: 'MinervaOrder.Threshold.Program.liftBlocks_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.liftBlocks_length

/-- info: 'MinervaOrder.Threshold.Program.liftBlocks_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.liftBlocks_correct

/-- info: 'MinervaOrder.Threshold.Program.check_liftBlockFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.check_liftBlockFork

/-- info: 'MinervaOrder.Threshold.Program.exists_checkedBlockFork_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.exists_checkedBlockFork_iff
