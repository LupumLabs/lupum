import Minerva.Affect.Trajectory

/-!
# Minting trajectories (register Q95)

This module extends the step rule of `Minerva.Affect.Trajectory` by minting. Labels are immutable
origins. A run keeps a live set and a seen set. A minting action runs when its support is live
and its minted labels are unseen.

* `MintSig.mint_partition`: the start and the minted labels are disjoint, and together they are
  the disjoint union of held, transferred and consumed labels.
* `MintSig.mrun_frame`: a frame lifts a minting run when the frame is unseen and the run mints no
  frame label.
* `mint_frame_fails`: the side condition is necessary. A run that mints `true` has no lift by the
  frame `{true}`.

So the frame law of `Sig.run_frame` is not unconditional with minting. A strength for a minting
trajectory needs a global name supply or a frame side condition.
-/

namespace Minerva.Affect.Trajectory

universe u

variable {L : Type u} [DecidableEq L]

/-! ## Register Q95: minting fresh origins

Labels are immutable origins. A minting action may add labels that the run has never seen. The
state of a run is the live set and the seen set. -/

/-- A signature whose actions may also mint fresh labels. -/
structure MintSig (L : Type u) extends Sig L where
  /-- The labels that an action mints. -/
  mint : Act → Finset L

namespace MintSig

variable (M : MintSig L)

/-- The step rule with minting. An action runs when its support is live and its minted labels
are unseen. It removes what it consumes or transfers and adds what it mints. -/
def mrun : Finset L × Finset L → List M.Act → Option (Finset L × Finset L)
  | st, [] => some st
  | (K, V), a :: w =>
    if M.req a ⊆ K ∧ M.mint a ∩ V = ∅ then
      mrun ((K \ M.drop a) ∪ M.mint a, V ∪ M.mint a) w
    else none

/-- The labels that a word mints. -/
def mintedOf (w : List M.Act) : Finset L := w.foldr (fun a N => M.mint a ∪ N) ∅

theorem mrun_append (st : Finset L × Finset L) (w v : List M.Act) :
    M.mrun st (w ++ v) = (M.mrun st w).bind (fun st' => M.mrun st' v) := by
  induction w generalizing st with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨K, V⟩ := st
    by_cases hr : M.req a ⊆ K ∧ M.mint a ∩ V = ∅
    · simp only [List.cons_append, mrun, if_pos hr, ih]
    · simp only [List.cons_append, mrun, if_neg hr, Option.bind_none]

theorem mintedOf_append (w v : List M.Act) :
    M.mintedOf (w ++ v) = M.mintedOf w ∪ M.mintedOf v := by
  induction w with
  | nil => simp [mintedOf]
  | cons a w ih =>
    change M.mint a ∪ M.mintedOf (w ++ v) = (M.mint a ∪ M.mintedOf w) ∪ M.mintedOf v
    rw [ih, Finset.union_assoc]

/-- The extended partition: the start and the minted labels are disjoint, and together they are
the disjoint union of held, transferred and consumed labels. -/
theorem mint_partition {H K V : Finset L} (w : List M.Act) (h : M.mrun (H, H) w = some (K, V)) :
    V = H ∪ M.mintedOf w ∧ Disjoint H (M.mintedOf w) ∧
      Partition3 V K (M.transferredOf w) (M.consumedOf w) := by
  induction w using List.reverseRecOn generalizing K V with
  | nil =>
    simp only [mrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simp [mintedOf], by simp [mintedOf], fun l => by
      simp [Sig.transferredOf, Sig.consumedOf], fun l _ => by simp [Sig.transferredOf],
      fun l _ => by simp [Sig.consumedOf], fun l _ => by simp [Sig.consumedOf]⟩
  | append_singleton w a ih =>
    rw [M.mrun_append] at h
    cases h₁ : M.mrun (H, H) w with
    | none => simp [h₁] at h
    | some st =>
      obtain ⟨K₁, V₁⟩ := st
      obtain ⟨hV, hH, hP⟩ := ih h₁
      simp only [h₁, Option.bind_some, mrun] at h
      split_ifs at h with hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hreq, hmint⟩ := hr
      have hm : ∀ l, l ∈ M.mint a → l ∉ V₁ := fun l hl hv => by
        have : l ∈ M.mint a ∩ V₁ := Finset.mem_inter.mpr ⟨hl, hv⟩
        simp [hmint] at this
      have hmA : M.mintedOf [a] = M.mint a := by simp [mintedOf]
      rw [M.mintedOf_append, Sig.transferredOf_append, Sig.consumedOf_append, hmA]
      subst hV
      refine ⟨by rw [Finset.union_assoc], ?_, ?_⟩
      · rw [Finset.disjoint_union_right]
        exact ⟨hH, Finset.disjoint_left.mpr fun l hl hl' =>
          hm l hl' (Finset.mem_union_left _ hl)⟩
      · have hT : M.transferredOf [a] = M.transfer a := by simp [Sig.transferredOf]
        have hC : M.consumedOf [a] = M.consume a := by simp [Sig.consumedOf]
        rw [hT, hC]
        clear ih h₁
        refine ⟨fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩ <;>
        · have h1 := hP.cover l
          have h2 := hP.ab l
          have h3 := hP.ac l
          have h4 := hP.bc l
          have h5 : l ∈ M.consume a → l ∈ K₁ := fun h => hreq (M.consume_sub a h)
          have h6 : l ∈ M.transfer a → l ∈ K₁ := fun h => hreq (M.transfer_sub a h)
          have h7 : l ∈ M.consume a → l ∉ M.transfer a := fun h =>
            Finset.disjoint_left.mp (M.disjoint a) h
          have h8 := hm l
          simp only [Sig.drop, Finset.mem_sdiff, Finset.mem_union] at h1 h8 ⊢
          grind

/-- A frame lifts a minting run when the frame is unseen and the run mints no frame label. -/
theorem mrun_frame {K V K' V' F : Finset L} (w : List M.Act) (hKV : K ⊆ V) (hd : Disjoint V F)
    (hm : Disjoint (M.mintedOf w) F) (h : M.mrun (K, V) w = some (K', V')) :
    M.mrun (K ∪ F, V ∪ F) w = some (K' ∪ F, V' ∪ F) := by
  induction w generalizing K V with
  | nil =>
    simp only [mrun, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons a w ih =>
    change Disjoint (M.mint a ∪ M.mintedOf w) F at hm
    rw [Finset.disjoint_union_left] at hm
    simp only [mrun] at h ⊢
    split_ifs at h with hr
    obtain ⟨hreq, hmint⟩ := hr
    have hF : ∀ l, l ∈ V → l ∉ F := fun l hl => Finset.disjoint_left.mp hd hl
    have hmF : ∀ l, l ∈ M.mint a → l ∉ F := fun l hl => Finset.disjoint_left.mp hm.1 hl
    have hmV : ∀ l, l ∈ M.mint a → l ∉ V := fun l hl hv => by
      have : l ∈ M.mint a ∩ V := Finset.mem_inter.mpr ⟨hl, hv⟩
      simp [hmint] at this
    have hdr : ∀ l, l ∈ M.drop a → l ∈ K := fun l hl => hreq (M.drop_sub a hl)
    have hc : M.req a ⊆ K ∪ F ∧ M.mint a ∩ (V ∪ F) = ∅ := by
      refine ⟨hreq.trans Finset.subset_union_left, Finset.eq_empty_of_forall_notMem ?_⟩
      intro l hl
      simp only [Finset.mem_inter, Finset.mem_union] at hl
      grind
    rw [if_pos hc]
    have e1 : (K ∪ F) \ M.drop a ∪ M.mint a = (K \ M.drop a ∪ M.mint a) ∪ F := by
      ext l
      have := hF l
      have := hKV (a := l)
      have := hdr l
      simp only [Finset.mem_sdiff, Finset.mem_union]
      grind
    have e2 : V ∪ F ∪ M.mint a = (V ∪ M.mint a) ∪ F := by
      rw [Finset.union_assoc, Finset.union_comm F, ← Finset.union_assoc]
    rw [e1, e2]
    refine ih ?_ ?_ hm.2 h
    · intro l hl
      have := hKV (a := l)
      simp only [Finset.mem_sdiff, Finset.mem_union] at hl ⊢
      grind
    · rw [Finset.disjoint_union_left]
      exact ⟨hd, hm.1⟩

end MintSig

/-- One action that mints the label `true` and needs nothing. -/
def mintTrue : MintSig Bool where
  Act := Unit
  req _ := ∅
  consume _ := ∅
  transfer _ := ∅
  disjoint _ := Finset.disjoint_empty_left _
  consume_sub _ := Finset.empty_subset _
  transfer_sub _ := Finset.empty_subset _
  mint _ := {true}

/-- The frame condition is needed: the run that mints `true` from `{false}` has no lift by the
frame `{true}`. -/
theorem mint_frame_fails :
    (mintTrue.mrun ({false}, {false}) [()]).isSome = true ∧
      (mintTrue.mrun ({false} ∪ {true}, {false} ∪ {true}) [()]).isSome = false := by
  decide

end Minerva.Affect.Trajectory

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.Trajectory.MintSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig

/-- info: 'Minerva.Affect.Trajectory.MintSig.mrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mrun

/-- info: 'Minerva.Affect.Trajectory.MintSig.mintedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mintedOf

/-- info: 'Minerva.Affect.Trajectory.MintSig.mrun_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mrun_append

/-- info: 'Minerva.Affect.Trajectory.MintSig.mintedOf_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mintedOf_append

/-- info: 'Minerva.Affect.Trajectory.MintSig.mint_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mint_partition

/-- info: 'Minerva.Affect.Trajectory.MintSig.mrun_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.MintSig.mrun_frame

/-- info: 'Minerva.Affect.Trajectory.mintTrue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.mintTrue

/-- info: 'Minerva.Affect.Trajectory.mint_frame_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Trajectory.mint_frame_fails
