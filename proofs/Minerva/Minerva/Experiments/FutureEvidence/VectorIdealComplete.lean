import Minerva.Experiments.FutureEvidence.VectorBackwardGrid
import Minerva.Experiments.FutureEvidence.VectorIdealList

/-!
# Completeness of bounded omega-ideal lists under a run bound

 (report lines 299-303, the maximal losing ideals), audited; C2 (completeness under
`C_run(p)`); audit G11b. The model is the source of `VectorBoxInvariant` with `d`
counters. `checkB_sound` of `VectorIdealList` holds on every source; this file proves the
converse under the hypothesis `RunBound S L` of `VectorBackwardGrid`.

Put `R = Rg S L`. An endpoint is bounded when every finite coordinate is below `R`
(`Bounded`): its coordinates are in the alphabet `coords R = {ω, 0, ..., R - 1}`, so a
coordinate needs ⌈log₂(R+1)⌉ bits. `allEndpoints R d` lists all of them, `(R + 1)^d` in all
(`card_bounded`, `mem_allEndpoints`).

Under the run bound, clipping at `R` keeps every winning set (`clip_win`), because the
minimal winners are at most `R`. `capE R u` replaces each finite coordinate at least `R`
by ω. A member of the ideal of `capE R u` clips into the ideal of `u`, so `capE` keeps a
losing ideal losing (`lose_capE`). For a losing `x`, the endpoint `omegaOf R x` keeps the
coordinates below `R` and puts ω elsewhere; its ideal holds `x` (`mem_omegaOf`) and loses
(`lose_omegaOf`). So every loser lies in a bounded losing ideal (`lose_in_bounded_ideal`).

`records S L` lists, at each control, the bounded endpoints whose ideals lose; at most
`(R + 1)^d` of them per control (`records_length_le`). That theorem bounds the count only:
the explicit list of `n (R + 1)^d` records can be exponential in the input size. Record size,
index length and record count are separate quantities. Their family is the losing set
(`fam_records`), so it avoids every seed and is closed under every enabled edge
(`records_forward_closed`). With `checkB_iff` this gives `checkB_complete`: the list passes
the checker at every loser. With `checkB_sound` the checker is exact (`checkB_exact`).
The construction is classical; no complexity claim is made.

The pin is `thmC` of `VectorIdealList`. Its run bound is `L = 1` (`thmC_runBound`), so
`R = 4` (`thmC_Rg`). The three C1 records `(1,ω)`, `(3,1)` and `(ω,0)` are bounded at
`R = 4` (`thmC_records_bounded`), and the complete list passes at `(2,1)`
(`thmC_complete`).
-/

namespace Minerva.Experiments.FutureEvidence.VectorIdealComplete

open VectorBoxInvariant VectorWidthBound VectorClip VectorRun VectorBackwardGrid
  VectorIdealList

variable {d : Nat}

/-! ## Bounded endpoints -/

/-- An endpoint coordinate is ω or a number below `R`. -/
def okB (R : Nat) : Option Nat → Prop
  | none => True
  | some m => m < R

instance decOkB (R : Nat) : ∀ o, Decidable (okB R o)
  | none => isTrue trivial
  | some m => inferInstanceAs (Decidable (m < R))

/-- Every finite coordinate of `u` is below `R`. -/
def Bounded (R : Nat) (u : Endpoint d) : Prop := ∀ j, okB R (u j)

instance decBounded (R : Nat) (u : Endpoint d) : Decidable (Bounded R u) :=
  inferInstanceAs (Decidable (∀ j, okB R (u j)))

/-- The coordinate values ω and `0, ..., R - 1`. -/
def coords (R : Nat) : List (Option Nat) := none :: (List.range R).map some

/-- An endpoint with first coordinate `o` and the other coordinates of `u`. -/
def consE {k : Nat} (o : Option Nat) (u : Endpoint k) : Endpoint (k + 1) :=
  fun j => if h : j.val = 0 then o else u ⟨j.val - 1, by have := j.isLt; omega⟩

/-- All bounded endpoints with `k` coordinates. -/
def allEndpoints (R : Nat) : (k : Nat) → List (Endpoint k)
  | 0 => [fun j => j.elim0]
  | k + 1 => (allEndpoints R k).flatMap fun u => (coords R).map fun o => consE o u

private theorem mem_coords {R : Nat} {o : Option Nat} : o ∈ coords R ↔ okB R o := by
  cases o with
  | none => simp [coords, okB]
  | some m => simp [coords, okB]

private theorem length_flatMap_const {α β : Type} {f : α → List β} {c : Nat} :
    ∀ l : List α, (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      length_flatMap_const l fun a' m => h a' (List.mem_cons_of_mem _ m), List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- There are `(R + 1)^k` bounded endpoints. -/
theorem card_bounded (R : Nat) : ∀ k, (allEndpoints R k).length = (R + 1) ^ k
  | 0 => rfl
  | k + 1 => by
    have hc : ∀ u ∈ allEndpoints R k, ((coords R).map fun o => consE o u).length = R + 1 :=
      fun u _ => by simp [coords]
    rw [allEndpoints, length_flatMap_const _ hc, card_bounded R k, Nat.pow_succ]

private theorem consE_split {k : Nat} (u : Endpoint (k + 1)) :
    u = consE (u 0) fun j => u j.succ := by
  funext j
  unfold consE
  split
  · exact congrArg u (Fin.ext (by simpa using ‹j.val = 0›))
  · exact congrArg u (Fin.ext (by simp; omega))

/-- The list holds exactly the bounded endpoints. -/
theorem mem_allEndpoints {R : Nat} : ∀ {k} {u : Endpoint k}, u ∈ allEndpoints R k ↔ Bounded R u
  | 0, u => by
    have : u = fun j => j.elim0 := funext fun j => j.elim0
    subst this
    exact ⟨fun _ j => j.elim0, fun _ => List.mem_singleton_self _⟩
  | k + 1, u => by
    constructor
    · intro h
      obtain ⟨u', hu', ho⟩ := List.mem_flatMap.1 h
      obtain ⟨o, mo, rfl⟩ := List.mem_map.1 ho
      intro j
      unfold consE
      split
      · exact mem_coords.1 mo
      · exact (mem_allEndpoints.1 hu') _
    · intro h
      rw [consE_split u]
      exact List.mem_flatMap.2 ⟨_, mem_allEndpoints.2 fun j => h j.succ,
        List.mem_map.2 ⟨u 0, mem_coords.2 (h 0), rfl⟩⟩

/-! ## Clipping and omega replacement -/

variable {S : Source d}

/-- Under the run bound clipping at `Rg S L` keeps every winning set. -/
theorem clip_win {L : Nat} (hL : RunBound S L) (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ Win S v (clip (Rg S L) x) :=
  win_clip_iff (fun _ _ hp i => minWin_le_Rg hL hp i) v x

/-- Each finite coordinate at least `R` becomes ω. -/
def capE (R : Nat) (u : Endpoint d) : Endpoint d :=
  fun j => (u j).bind fun m => if R ≤ m then none else some m

theorem bounded_capE (R : Nat) (u : Endpoint d) : Bounded R (capE R u) := fun j => by
  unfold capE
  cases u j with
  | none => trivial
  | some m =>
    by_cases h : R ≤ m
    · simp [h, okB]
    · simp only [Option.bind_some, h, if_false, okB]
      omega

theorem leI_capE (R : Nat) (u : Endpoint d) : leI u (capE R u) := fun j => by
  unfold capE
  cases u j with
  | none => trivial
  | some m =>
    by_cases h : R ≤ m
    · simp [h, leO]
    · simp [h, leO]

/-- A member of the ideal of `capE R u` clips into the ideal of `u`. -/
theorem memI_clip_of_capE {R : Nat} {u : Endpoint d} {y : Vec d} (h : memI (capE R u) y) :
    memI u (clip R y) := fun j => by
  have hj := h j
  unfold capE at hj
  show okI (u j) (min (y j) R)
  revert hj
  cases u j with
  | none => intro; trivial
  | some m =>
    by_cases hm : R ≤ m
    · simp only [Option.bind_some, hm, if_true, okI]
      intro
      omega
    · simp only [Option.bind_some, hm, if_false, okI]
      intro
      omega

/-- Under the run bound `capE (Rg S L)` keeps a losing ideal losing. -/
theorem lose_capE {L : Nat} (hL : RunBound S L) {v : Fin S.n} {u : Endpoint d}
    (lose : ∀ x, memI u x → ¬ Win S v x) (y : Vec d) (hy : memI (capE (Rg S L) u) y) :
    ¬ Win S v y := fun w => lose _ (memI_clip_of_capE hy) ((clip_win hL v y).1 w)

/-- The coordinates below `R` stay; the others become ω. -/
def omegaOf (R : Nat) (x : Vec d) : Endpoint d := capE R fun j => some (x j)

theorem mem_omegaOf (R : Nat) (x : Vec d) : memI (omegaOf R x) x :=
  leI_iff.2 (leI_capE R _) x fun _ => Nat.le_refl _

/-- Under the run bound the ideal of `omegaOf (Rg S L) x` loses when `x` loses. -/
theorem lose_omegaOf {L : Nat} (hL : RunBound S L) {v : Fin S.n} {x : Vec d}
    (lose : ¬ Win S v x) (y : Vec d) (hy : memI (omegaOf (Rg S L) x) y) : ¬ Win S v y :=
  lose_capE hL (u := fun j => some (x j)) (fun _ hz w => lose (win_mono w fun j => hz j)) y hy

/-- Under the run bound every loser lies in a bounded losing ideal. -/
theorem lose_in_bounded_ideal {L : Nat} (hL : RunBound S L) {v : Fin S.n} {x : Vec d}
    (lose : ¬ Win S v x) :
    ∃ u, Bounded (Rg S L) u ∧ memI u x ∧ ∀ y, memI u y → ¬ Win S v y :=
  ⟨_, bounded_capE _ _, mem_omegaOf _ x, lose_omegaOf hL lose⟩

/-! ## The complete record list -/

open Classical in
variable (S) in
/-- At `v`, the bounded endpoints whose ideals lose. -/
noncomputable def recordsAt (L : Nat) (v : Fin S.n) : List (Endpoint d) :=
  (allEndpoints (Rg S L) d).filter fun u => decide (∀ x, memI u x → ¬ Win S v x)

variable (S) in
/-- The record list: each control with its bounded losing endpoints. -/
noncomputable def records (L : Nat) : List (Fin S.n × Endpoint d) :=
  (List.finRange S.n).flatMap fun v => (recordsAt S L v).map (Prod.mk v)

theorem mem_recordsAt {L : Nat} {v : Fin S.n} {u : Endpoint d} :
    u ∈ recordsAt S L v ↔ Bounded (Rg S L) u ∧ ∀ x, memI u x → ¬ Win S v x := by
  classical
  unfold recordsAt
  rw [List.mem_filter, mem_allEndpoints, decide_eq_true_iff]

theorem mem_records {L : Nat} {v : Fin S.n} {u : Endpoint d} :
    (v, u) ∈ records S L ↔ u ∈ recordsAt S L v := by
  unfold records
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨w, _, h⟩
    obtain ⟨u', hu', eq⟩ := List.mem_map.1 h
    cases eq
    exact hu'
  · intro h
    exact ⟨v, List.mem_finRange v, List.mem_map.2 ⟨u, h, rfl⟩⟩

/-- At most `(Rg S L + 1)^d` records per control. -/
theorem records_length_le (L : Nat) (v : Fin S.n) :
    (recordsAt S L v).length ≤ (Rg S L + 1) ^ d := by
  unfold recordsAt
  exact card_bounded (Rg S L) d ▸ List.length_filter_le _ _

/-- Under the run bound the record family is the losing set. -/
theorem fam_records {L : Nat} (hL : RunBound S L) (v : Fin S.n) :
    fam S (records S L) v = Lose S v := by
  ext x
  constructor
  · rintro ⟨u, m, hx⟩
    exact (mem_recordsAt.1 (mem_records.1 m)).2 x hx
  · intro lose
    obtain ⟨u, hb, hx, hu⟩ := lose_in_bounded_ideal hL lose
    exact ⟨u, mem_records.2 (mem_recordsAt.2 ⟨hb, hu⟩), hx⟩

/-- Under the run bound the record family avoids every seed and is closed under every
enabled edge. -/
theorem records_forward_closed {L : Nat} (hL : RunBound S L) :
    (∀ w, ∀ s ∈ S.seeds w, ∀ x ∈ fam S (records S L) w, ¬ s ≤ x) ∧
      ∀ e ∈ S.edges, ∀ x ∈ fam S (records S L) e.src, e.a ≤ x →
        x - e.a + e.b ∈ fam S (records S L) e.dst := by
  refine ⟨fun w s hs x hx le => ?_, fun e he x hx guard => ?_⟩
  · rw [fam_records hL] at hx
    exact hx (win_mono (win_of_covers ⟨s, hs, le_rfl⟩) le)
  · rw [fam_records hL] at hx ⊢
    exact lose_step he hx guard

/-- Completeness: under the run bound the record list passes the checker at every loser. -/
theorem checkB_complete {L : Nat} (hL : RunBound S L) {v : Fin S.n} {q : Vec d}
    (lose : ¬ Win S v q) : checkB S (records S L) v q = true := by
  obtain ⟨avoid, closed⟩ := records_forward_closed hL
  refine (checkB_iff _ v q).2 ⟨?_, avoid, closed⟩
  rw [fam_records hL]
  exact lose

/-- Under the run bound the checker on the record list decides losing. -/
theorem checkB_exact {L : Nat} (hL : RunBound S L) (v : Fin S.n) (q : Vec d) :
    ¬ Win S v q ↔ checkB S (records S L) v q = true :=
  ⟨checkB_complete hL, checkB_sound⟩

/-! ## The pin: Theorem C -/

theorem thmC_Rg : Rg thmC 1 = 4 := by decide

/-- Every winner of `thmC` lies above `(2,2)` or above `(4,1)`, the requirement of the
second loop at the seed. So the run bound holds at `L = 1`. -/
theorem thmC_runBound : RunBound thmC 1 := by
  have incl : UpperIncl thmC fun _ => [vec2 2 2, vec2 4 1] := by unfold UpperIncl; decide
  intro v x w
  obtain ⟨c, hc, le⟩ := win_mem_up incl w
  have hv : v = 0 := Fin.ext (Nat.lt_one_iff.1 v.isLt)
  subst hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, [], vec2 2 2, .nil 0, List.mem_singleton_self _, Nat.zero_le _, le⟩
  · refine ⟨0, [⟨0, 0, vec2 2 1, vec2 0 4⟩], vec2 2 2,
      .cons (List.mem_cons_of_mem _ List.mem_cons_self) rfl (.nil 0),
      List.mem_singleton_self _, Nat.le_refl _, le_trans ?_ le⟩
    decide

/-- The three records of `thmC_accept` are bounded at `R = 4`. -/
theorem thmC_records_bounded : ∀ r ∈ thmCRecords, Bounded (Rg thmC 1) r.2 := by
  rw [thmC_Rg]
  decide

/-- The complete record list passes the checker at the losing query `(2,1)`. -/
theorem thmC_complete : checkB thmC (records thmC 1) 0 (vec2 2 1) = true :=
  checkB_complete thmC_runBound thmC_lose

end Minerva.Experiments.FutureEvidence.VectorIdealComplete

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.okB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.okB

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.decOkB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.decOkB

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.Bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.Bounded

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.decBounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.decBounded

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.coords' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.coords

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.consE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.consE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.allEndpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.allEndpoints

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.card_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.card_bounded

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_allEndpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_allEndpoints

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.clip_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.clip_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.capE' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.capE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.bounded_capE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.bounded_capE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.leI_capE' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.leI_capE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.memI_clip_of_capE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.memI_clip_of_capE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_capE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_capE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.omegaOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.omegaOf

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_omegaOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_omegaOf

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_omegaOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_omegaOf

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_in_bounded_ideal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.lose_in_bounded_ideal

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.recordsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.recordsAt

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.records

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_recordsAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_recordsAt

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.mem_records

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.records_length_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.records_length_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.fam_records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.fam_records

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.records_forward_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.records_forward_closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.checkB_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.checkB_complete

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.checkB_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.checkB_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_Rg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_Rg

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_runBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_runBound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_records_bounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_records_bounded

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealComplete.thmC_complete
