import MinervaOrder.IntuitionisticBoundaryAtoms
import MinervaOrder.IntuitionisticBoundaryCoverage
import MinervaOrder.IntuitionisticGates
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! One flat gate list decides the bad-assignment predicate for a whole boundary. -/

namespace MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

open BoundaryAssignment

/-! ## Index types and their numbering -/

/-- One closed-implication block: a seed, then four gates per observed world. -/
abbrev ChainSlot (n : ℕ) := Fin 1 ⊕ (Fin n × Fin 4)

abbrev chainSize (n : ℕ) : ℕ := 1 + n * 4

def chainEquiv (n : ℕ) : ChainSlot n ≃ Fin (chainSize n) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- Reconstruction gates: one block per formula node and observed world. -/
abbrev ReconIdx (n k : ℕ) := Fin k × (Fin n × ChainSlot n)

abbrev reconSize (n k : ℕ) : ℕ := k * (n * chainSize n)

def reconEquiv (n k : ℕ) : ReconIdx n k ≃ Fin (reconSize n k) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (chainEquiv n)).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Local-law gates: four per explicit implication and observed world. -/
abbrev NonlocalIdx (n h : ℕ) := Fin (h * n) × Fin 4

abbrev nonlocalSize (n h : ℕ) : ℕ := h * n * 4

def nonlocalEquiv (n h : ℕ) : NonlocalIdx n h ≃ Fin (nonlocalSize n h) := finProdFinEquiv

/-- Inclusion gates: three per accessible world pair and explicit implication. -/
abbrev EdgeIdx (n h : ℕ) := Fin (n * n * h) × Fin 3

abbrev edgeSize (n h : ℕ) : ℕ := n * n * h * 3

def edgeEquiv (n h : ℕ) : EdgeIdx n h ≃ Fin (edgeSize n h) := finProdFinEquiv

/-- One membership block: a seed, two gates per explicit implication, then the disjunction. -/
abbrev MemberSlot (h : ℕ) := (Fin 1 ⊕ (Fin h × Fin 2)) ⊕ Fin 1

abbrev memberSlotSize (h : ℕ) : ℕ := (1 + h * 2) + 1

def memberSlotEquiv (h : ℕ) : MemberSlot h ≃ Fin (memberSlotSize h) :=
  (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl _)).trans finSumFinEquiv

/-- Membership gates: one block per observed world and excluded profile. -/
abbrev MemberIdx (n h d : ℕ) := Fin (n * d) × MemberSlot h

abbrev memberSize (n h d : ℕ) : ℕ := n * d * memberSlotSize h

def memberEquiv (n h d : ℕ) : MemberIdx n h d ≃ Fin (memberSize n h d) :=
  (Equiv.prodCongr (Equiv.refl _) (memberSlotEquiv h)).trans finProdFinEquiv

/-- Two constants, the five regions, and eight final gates. -/
abbrev Idx (n k h d : ℕ) :=
  Fin 2 ⊕ (ReconIdx n k ⊕ (NonlocalIdx n h ⊕ (EdgeIdx n h ⊕ (MemberIdx n h d ⊕ Fin 8))))

abbrev size (n k h d : ℕ) : ℕ :=
  2 + (reconSize n k + (nonlocalSize n h + (edgeSize n h + (memberSize n h d + 8))))

def idxEquiv (n k h d : ℕ) : Idx n k h d ≃ Fin (size n k h d) :=
  (Equiv.sumCongr (Equiv.refl (Fin 2))
    ((Equiv.sumCongr (reconEquiv n k)
      ((Equiv.sumCongr (nonlocalEquiv n h)
        ((Equiv.sumCongr (edgeEquiv n h)
          ((Equiv.sumCongr (memberEquiv n h d) (Equiv.refl (Fin 8))).trans finSumFinEquiv)).trans
            finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Numeric position of an index in the gate list. -/
def pos {n k h d : ℕ} (idx : Idx n k h d) : ℕ := (idxEquiv n k h d idx).val

/-! ## Closed-form positions -/

def chainPos {n : ℕ} : ChainSlot n → ℕ
  | .inl _ => 0
  | .inr (v, o) => 1 + (v.val * 4 + o.val)

def memberPos {h : ℕ} : MemberSlot h → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr (t, o)) => 1 + (t.val * 2 + o.val)
  | .inr _ => 1 + h * 2

theorem chainEquiv_val {n : ℕ} (s : ChainSlot n) : (chainEquiv n s).val = chainPos s := by
  cases s with
  | inl c => simp [chainEquiv, chainPos]
  | inr vo =>
    obtain ⟨v, o⟩ := vo
    simp [chainEquiv, chainPos, finProdFinEquiv, Fin.natAdd]
    ring

theorem memberSlotEquiv_val {h : ℕ} (s : MemberSlot h) :
    (memberSlotEquiv h s).val = memberPos s := by
  rcases s with (c | ⟨t, o⟩) | c
  · simp only [memberSlotEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Equiv.refl_apply, Fin.val_castAdd, memberPos, Fin.val_eq_zero]
  · simp only [memberSlotEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_natAdd,
      Fin.val_castAdd, memberPos]
    simp only [finProdFinEquiv, Equiv.coe_fn_mk]
    ring
  · simp only [memberSlotEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Equiv.refl_apply, Fin.val_natAdd, memberPos, Fin.val_eq_zero,
      Nat.add_zero]

variable {n k h d : ℕ}

abbrev reconBase (n : ℕ) (j : Fin k) (w : Fin n) : ℕ := 2 + (j.val * n + w.val) * chainSize n

abbrev nonlocalBase (n k h : ℕ) (u : Fin (h * n)) : ℕ := 2 + reconSize n k + u.val * 4

abbrev edgeBase (n k h : ℕ) (e : Fin (n * n * h)) : ℕ :=
  2 + reconSize n k + nonlocalSize n h + e.val * 3

abbrev memberBase (n k h d : ℕ) (u : Fin (n * d)) : ℕ :=
  2 + reconSize n k + nonlocalSize n h + edgeSize n h + u.val * memberSlotSize h

abbrev finalBase (n k h d : ℕ) : ℕ :=
  2 + reconSize n k + nonlocalSize n h + edgeSize n h + memberSize n h d

theorem pos_const (c : Fin 2) : pos (n := n) (k := k) (h := h) (d := d) (.inl c) = c.val := by
  simp [pos, idxEquiv]

theorem pos_recon (j : Fin k) (w : Fin n) (s : ChainSlot n) :
    pos (h := h) (d := d) (.inr (.inl (j, (w, s)))) = reconBase n j w + chainPos s := by
  simp only [pos, idxEquiv, reconEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Sum.map_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Fin.val_natAdd, Fin.val_castAdd]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, chainEquiv_val]
  ring

theorem pos_nonlocal (u : Fin (h * n)) (o : Fin 4) :
    pos (k := k) (d := d) (.inr (.inr (.inl (u, o)))) = nonlocalBase n k h u + o.val := by
  simp only [pos, idxEquiv, nonlocalEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Sum.map_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
    Fin.val_castAdd]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

theorem pos_edge (e : Fin (n * n * h)) (o : Fin 3) :
    pos (k := k) (d := d) (.inr (.inr (.inr (.inl (e, o))))) = edgeBase n k h e + o.val := by
  simp only [pos, idxEquiv, edgeEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Sum.map_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd,
    Fin.val_castAdd]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ring

theorem pos_member (u : Fin (n * d)) (s : MemberSlot h) :
    pos (k := k) (.inr (.inr (.inr (.inr (.inl (u, s)))))) = memberBase n k h d u + memberPos s := by
  simp only [pos, idxEquiv, memberEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    Sum.map_inl, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Fin.val_natAdd, Fin.val_castAdd]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, memberSlotEquiv_val]
  ring

theorem pos_final (s : Fin 8) :
    pos (n := n) (k := k) (h := h) (d := d) (.inr (.inr (.inr (.inr (.inr s))))) =
      finalBase n k h d + s.val := by
  simp only [pos, idxEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right, Equiv.refl_apply, Fin.val_natAdd]
  ring

theorem pos_lt_size (idx : Idx n k h d) : pos idx < size n k h d := (idxEquiv n k h d idx).isLt


/-! ## Gates -/

section Gates

variable {a : ℕ} {F : Frame n}
variable (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)

/-- The value gate of one reconstruction block: its last chain slot. -/
abbrev valuePos (n : ℕ) (j : Fin k) (w : Fin n) : ℕ := reconBase n j w + n * 4

/-- The boundary bit of implication node `j` at pending world `w`. -/
abbrev atomIndex (w : Fin n) (j : Fin k) : ℕ :=
  code.impOrdinalAt j + code.impCount * pendingOrdinal P w

/-- Chain gates of a closed implication: reachable operand checks and reachable pending bits. -/
def chainGate (j : Fin k) (w : Fin n) (l r : Fin j) : ChainSlot n → Gate
  | .inl _ => .top
  | .inr (v, o) =>
    if o.val = 0 then
      if F.access w v then
        .imp (valuePos n (Fin.castLE j.isLt.le l) v) (valuePos n (Fin.castLE j.isLt.le r) v)
      else .top
    else if o.val = 1 then
      if F.access w v && !(P.rows v).closed then .atom (atomIndex P code v j) else .top
    else if o.val = 2 then
      .and (reconBase n j w + v.val * 4) (reconBase n j w + chainPos (.inr (v, ⟨0, by omega⟩)))
    else
      .and (reconBase n j w + chainPos (.inr (v, ⟨2, by omega⟩)))
        (reconBase n j w + chainPos (.inr (v, ⟨1, by omega⟩)))

/-- One reconstruction block; nodes other than closed implications use only the value slot. -/
def reconGate (j : Fin k) (w : Fin n) (s : ChainSlot n) : Gate :=
  match code.instruction j with
  | .imp l r =>
    if (P.rows w).closed then chainGate P code j w l r s
    else if chainPos s = n * 4 then .atom (atomIndex P code w j) else .top
  | .atom x => if chainPos s = n * 4 then (if M.value x w then .top else .bot) else .top
  | .bot => if chainPos s = n * 4 then .bot else .top
  | .top => .top
  | .and l r =>
    if chainPos s = n * 4 then
      .and (valuePos n (Fin.castLE j.isLt.le l) w) (valuePos n (Fin.castLE j.isLt.le r) w)
    else .top
  | .or l r =>
    if chainPos s = n * 4 then
      .or (valuePos n (Fin.castLE j.isLt.le l) w) (valuePos n (Fin.castLE j.isLt.le r) w)
    else .top

abbrev prevNonlocal (n k : ℕ) (u : ℕ) : ℕ :=
  if u = 0 then 0 else 2 + reconSize n k + (u - 1) * 4 + 3

/-- Local-law violation of one implication at one world, chained by disjunction. -/
noncomputable def nonlocalGate (u : Fin (code.impCount * n)) (o : Fin 4) : Gate :=
  let tw := finProdFinEquiv.symm u
  let at_ := code.implicationAt (code.impEquiv.symm tw.1)
  if o.val = 0 then .and (valuePos n at_.position tw.2) (valuePos n at_.antecedent tw.2)
  else if o.val = 1 then .imp (valuePos n at_.consequent tw.2) 0
  else if o.val = 2 then
    .and (nonlocalBase n k code.impCount u + 0) (nonlocalBase n k code.impCount u + 1)
  else .or (prevNonlocal n k u.val) (nonlocalBase n k code.impCount u + 2)

abbrev prevEdge (n k h : ℕ) (e : ℕ) : ℕ :=
  if e = 0 then 0 else 2 + reconSize n k + nonlocalSize n h + (e - 1) * 3 + 2

/-- Inclusion failure of one implication along one accessible pair, chained by disjunction. -/
noncomputable def edgeGate (e : Fin (n * n * code.impCount)) (o : Fin 3) : Gate :=
  let pair := finProdFinEquiv.symm e
  let wv := finProdFinEquiv.symm pair.1
  let position := (code.implicationAt (code.impEquiv.symm pair.2)).position
  if o.val = 0 then
    if F.access wv.1 wv.2 then .imp (valuePos n position wv.2) 0 else .bot
  else if o.val = 1 then
    if F.access wv.1 wv.2 then
      .and (valuePos n position wv.1) (edgeBase n k code.impCount e + 0)
    else .bot
  else .or (prevEdge n k code.impCount e.val) (edgeBase n k code.impCount e + 1)

abbrev prevMember (n k h : ℕ) (u : ℕ) : ℕ :=
  if u = 0 then 0 else
    2 + reconSize n k + nonlocalSize n h + edgeSize n h + (u - 1) * memberSlotSize h + (1 + h * 2)

/-- Equality of one world's profile with one excluded profile, chained by disjunction. -/
noncomputable def memberGate (D : List (Signature a code)) (u : Fin (n * D.length)) : MemberSlot code.impCount → Gate
  | .inl (.inl _) =>
    let wr := finProdFinEquiv.symm u
    if (fun x => M.value x wr.1) = (D.get wr.2).1 then .top else .bot
  | .inl (.inr (t, o)) =>
    let wr := finProdFinEquiv.symm u
    let i := code.impEquiv.symm t
    let position := (code.implicationAt i).position
    if o.val = 0 then
      if (D.get wr.2).2 i then .and (valuePos n position wr.1) (valuePos n position wr.1)
      else .imp (valuePos n position wr.1) 0
    else
      .and (memberBase n k code.impCount D.length u + t.val * 2)
        (memberBase n k code.impCount D.length u + memberPos (.inl (.inr (t, ⟨0, by omega⟩))))
  | .inr _ =>
    .or (prevMember n k code.impCount u.val)
      (memberBase n k code.impCount D.length u + code.impCount * 2)

abbrev nonlocalResult (n k h : ℕ) : ℕ := prevNonlocal n k (h * n)

abbrev edgeResult (n k h : ℕ) : ℕ := prevEdge n k h (n * n * h)

abbrev memberResult (n k h d : ℕ) : ℕ := prevMember n k h (n * d)

/-- The bad-assignment conjunction: wrong root value and no admitted defect. -/
def finalGate (root : Fin k) (world : Fin n) (request : RootClaim) (d : ℕ) (s : Fin 8) : Gate :=
  let base := finalBase n k code.impCount d
  if s.val = 0 then .imp (valuePos n root world) 0
  else if s.val = 1 then .imp (base + 0) 0
  else if s.val = 2 then .imp (nonlocalResult n k code.impCount) 0
  else if s.val = 3 then .imp (edgeResult n k code.impCount) 0
  else if s.val = 4 then .imp (memberResult n k code.impCount d) 0
  else if s.val = 5 then .and (if request.value then base + 0 else base + 1) (base + 2)
  else if s.val = 6 then .and (base + 3) (base + 4)
  else .and (base + 5) (base + 6)

variable (root : Fin k) (world : Fin n) (request : RootClaim) (D : List (Signature a code))

noncomputable def gate : Idx n k code.impCount D.length → Gate
  | .inl c => if c.val = 0 then .bot else .top
  | .inr (.inl (j, (w, s))) => reconGate P M code j w s
  | .inr (.inr (.inl (u, o))) => nonlocalGate code u o
  | .inr (.inr (.inr (.inl (e, o)))) => edgeGate (F := F) code e o
  | .inr (.inr (.inr (.inr (.inl (u, s))))) => memberGate M code D u s
  | .inr (.inr (.inr (.inr (.inr s)))) => finalGate code root world request D.length s

/-- The complete gate list in position order. -/
noncomputable def gates : List Gate :=
  (List.finRange (size n k code.impCount D.length)).map fun p =>
    gate P M code root world request D ((idxEquiv n k code.impCount D.length).symm p)

theorem length_gates : (gates P M code root world request D).length = size n k code.impCount D.length := by
  simp [gates]

theorem gates_pos (idx : Idx n k code.impCount D.length) :
    (gates P M code root world request D)[pos idx]'(by rw [length_gates]; exact pos_lt_size idx) =
      gate P M code root world request D idx := by
  simp [gates, pos]

end Gates


/-! ## Every gate reads only earlier positions and admitted bits -/

section Bounds

variable {a : ℕ} {F : Frame n}
variable (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)

theorem valuePos_lt_reconBase (l j : Fin k) (v w : Fin n) (lt : l.val < j.val) :
    valuePos n l v < reconBase n j w := by
  have inner : l.val * n + v.val + 1 ≤ j.val * n + w.val := by
    have step : (l.val + 1) * n ≤ j.val * n := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at step
    have := v.isLt
    omega
  have scaled := Nat.mul_le_mul_right (chainSize n) inner
  simp only [valuePos, reconBase, chainSize] at scaled ⊢
  rw [Nat.succ_mul] at scaled
  omega

theorem valuePos_lt_recon (j : Fin k) (w : Fin n) : valuePos n j w < 2 + reconSize n k := by
  have inner : j.val * n + w.val + 1 ≤ k * n := by
    have step : (j.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n j.isLt
    rw [Nat.succ_mul] at step
    have := w.isLt
    omega
  have scaled := Nat.mul_le_mul_right (chainSize n) inner
  simp only [valuePos, reconBase, reconSize, chainSize] at scaled ⊢
  rw [Nat.succ_mul] at scaled
  rw [← Nat.mul_assoc]
  omega

theorem atomIndex_lt (w : Fin n) (j : Fin k) (pending : (P.rows w).closed = false)
    (imp : j ∈ code.impPositions) : atomIndex P code w j < width P code := by
  obtain ⟨i, _, position⟩ := Finset.mem_image.mp imp
  have ordinal : code.impOrdinalAt j < code.impCount := position ▸ code.impOrdinal_lt i
  have world : pendingOrdinal P w + 1 ≤ Fintype.card (PendingWorld P) :=
    pendingOrdinal_lt P ⟨w, pending⟩
  have scaled : code.impCount * (pendingOrdinal P w + 1) ≤ Fintype.card (PendingWorld P) * code.impCount := by
    rw [Nat.mul_comm (Fintype.card (PendingWorld P))]
    exact Nat.mul_le_mul_left _ world
  rw [Nat.mul_add, Nat.mul_one] at scaled
  simp only [atomIndex, width]
  omega

theorem prevMember_lt (h u : ℕ) (positive : 0 < u) :
    prevMember n k h u < 2 + reconSize n k + nonlocalSize n h + edgeSize n h + u * memberSlotSize h := by
  obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  simp only [prevMember, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, memberSlotSize]
  rw [Nat.succ_mul]
  omega

theorem chainGate_bounded (j : Fin k) (w : Fin n) (l r : Fin j) (s : ChainSlot n)
    (imp : j ∈ code.impPositions) :
    (chainGate P code j w l r s).Bounded (width P code) (reconBase n j w + chainPos s) := by
  rcases s with c | ⟨v, o⟩
  · trivial
  · have lv := valuePos_lt_reconBase (Fin.castLE j.isLt.le l) j v w l.isLt
    have rv := valuePos_lt_reconBase (Fin.castLE j.isLt.le r) j v w r.isLt
    rcases o with ⟨o, ho⟩
    simp only [chainPos]
    interval_cases o
    · simp only [chainGate, ↓reduceIte]
      split_ifs
      · exact ⟨by omega, by omega⟩
      · trivial
    · simp only [chainGate, Nat.one_ne_zero, ↓reduceIte]
      split_ifs with access
      · exact atomIndex_lt P code v j (by simpa using (Bool.and_eq_true_iff.mp access).2) imp
      · trivial
    · simp only [chainGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded, chainPos]
      omega
    · simp only [chainGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded, chainPos]
      omega

theorem reconGate_bounded (j : Fin k) (w : Fin n) (s : ChainSlot n) :
    (reconGate P M code j w s).Bounded (width P code) (reconBase n j w + chainPos s) := by
  cases inst : code.instruction j with
  | atom x =>
    simp only [reconGate, inst]
    split_ifs <;> trivial
  | bot =>
    simp only [reconGate, inst]
    split_ifs <;> trivial
  | top =>
    simp only [reconGate, inst]
    trivial
  | and l r =>
    have lv := valuePos_lt_reconBase (Fin.castLE j.isLt.le l) j w w l.isLt
    have rv := valuePos_lt_reconBase (Fin.castLE j.isLt.le r) j w w r.isLt
    simp only [reconGate, inst]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · trivial
  | or l r =>
    have lv := valuePos_lt_reconBase (Fin.castLE j.isLt.le l) j w w l.isLt
    have rv := valuePos_lt_reconBase (Fin.castLE j.isLt.le r) j w w r.isLt
    simp only [reconGate, inst]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · trivial
  | imp l r =>
    have imp : j ∈ code.impPositions := by
      obtain ⟨i, position⟩ := code.instruction_imp_position j l r inst
      exact position ▸ code.position_mem_impPositions i
    simp only [reconGate, inst]
    split_ifs with closed
    · exact chainGate_bounded P code j w l r s imp
    · exact atomIndex_lt P code w j (by simpa using closed) imp
    · trivial

theorem nonlocalGate_bounded (u : Fin (code.impCount * n)) (o : Fin 4) :
    (nonlocalGate code u o).Bounded (width P code) (nonlocalBase n k code.impCount u + o.val) := by
  have bound1 := valuePos_lt_recon (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).position
    (n := n) (finProdFinEquiv.symm u).2
  have bound2 := valuePos_lt_recon (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).antecedent
    (n := n) (finProdFinEquiv.symm u).2
  have bound3 := valuePos_lt_recon (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm u).1)).consequent
    (n := n) (finProdFinEquiv.symm u).2
  rcases o with ⟨o, ho⟩
  interval_cases o
  · simp only [nonlocalGate, ↓reduceIte, Gate.Bounded, nonlocalBase]
    omega
  · simp only [nonlocalGate, Nat.one_ne_zero, ↓reduceIte, Gate.Bounded, nonlocalBase]
    omega
  · simp only [nonlocalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded, nonlocalBase]
    omega
  · simp only [nonlocalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded, nonlocalBase, prevNonlocal]
    split_ifs <;> omega

theorem edgeGate_bounded (e : Fin (n * n * code.impCount)) (o : Fin 3) :
    (edgeGate (F := F) code e o).Bounded (width P code) (edgeBase n k code.impCount e + o.val) := by
  have bound1 := valuePos_lt_recon
    (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm e).2)).position (n := n)
    (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2
  have bound2 := valuePos_lt_recon
    (code.implicationAt (code.impEquiv.symm (finProdFinEquiv.symm e).2)).position (n := n)
    (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1
  rcases o with ⟨o, ho⟩
  interval_cases o
  · simp only [edgeGate, ↓reduceIte, edgeBase]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · trivial
  · simp only [edgeGate, Nat.one_ne_zero, ↓reduceIte, edgeBase]
    split_ifs
    · exact ⟨by omega, by omega⟩
    · trivial
  · simp only [edgeGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded, edgeBase, prevEdge]
    split_ifs <;> omega

theorem memberGate_bounded (D : List (Signature a code)) (u : Fin (n * D.length))
    (s : MemberSlot code.impCount) :
    (memberGate M code D u s).Bounded (width P code)
      (memberBase n k code.impCount D.length u + memberPos s) := by
  rcases s with (c | ⟨t, o⟩) | c
  · simp only [memberGate]
    split_ifs <;> trivial
  · have bound := valuePos_lt_recon (code.implicationAt (code.impEquiv.symm t)).position (n := n)
      (finProdFinEquiv.symm u).1
    have tb := t.isLt
    rcases o with ⟨o, ho⟩
    simp only [memberPos]
    interval_cases o
    · simp only [memberGate, ↓reduceIte, memberBase]
      split_ifs
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    · simp only [memberGate, Nat.one_ne_zero, ↓reduceIte, Gate.Bounded, memberBase, memberPos]
      omega
  · simp only [memberGate, memberPos, Gate.Bounded]
    have ub := u.isLt
    constructor
    · by_cases zero : u.val = 0
      · simp [prevMember, zero]
      · have := prevMember_lt (n := n) (k := k) code.impCount u.val (Nat.pos_of_ne_zero zero)
        simp only [memberBase, memberSlotSize] at this ⊢
        omega
    · simp only [memberBase, memberSlotSize]
      omega

theorem finalGate_bounded (root : Fin k) (world : Fin n) (request : RootClaim) (d : ℕ) (s : Fin 8) :
    (finalGate code root world request d s).Bounded (width P code)
      (finalBase n k code.impCount d + s.val) := by
  have rootBound : valuePos n root world < finalBase n k code.impCount d := by
    have := valuePos_lt_recon root world (k := k)
    simp only [finalBase]
    omega
  have nonlocalBound : nonlocalResult n k code.impCount < finalBase n k code.impCount d := by
    simp only [nonlocalResult, prevNonlocal, finalBase, nonlocalSize]
    split_ifs <;> omega
  have edgeBound : edgeResult n k code.impCount < finalBase n k code.impCount d := by
    simp only [edgeResult, prevEdge, finalBase, edgeSize]
    split_ifs <;> omega
  have memberBound : memberResult n k code.impCount d < finalBase n k code.impCount d := by
    by_cases zero : n * d = 0
    · simp [memberResult, prevMember, zero, finalBase]
    · have := prevMember_lt (n := n) (k := k) code.impCount (n * d) (Nat.pos_of_ne_zero zero)
      simp only [memberResult, finalBase, memberSize]
      simpa using this
  rcases s with ⟨s, hs⟩
  interval_cases s
  · simp only [finalGate, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    split_ifs <;> omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega
  · simp only [finalGate, Nat.reduceEqDiff, ↓reduceIte, Gate.Bounded]
    omega

variable (root : Fin k) (world : Fin n) (request : RootClaim) (D : List (Signature a code))

theorem gate_bounded (idx : Idx n k code.impCount D.length) :
    (gate P M code root world request D idx).Bounded (width P code) (pos idx) := by
  rcases idx with c | ⟨j, w, s⟩ | ⟨u, o⟩ | ⟨e, o⟩ | ⟨u, s⟩ | s
  · simp only [gate]
    split_ifs <;> trivial
  · rw [pos_recon]
    exact reconGate_bounded P M code j w s
  · rw [pos_nonlocal]
    exact nonlocalGate_bounded P code u o
  · rw [pos_edge]
    exact edgeGate_bounded P code e o
  · rw [pos_member]
    exact memberGate_bounded P M code D u s
  · rw [pos_final]
    exact finalGate_bounded P code root world request D.length s

theorem gates_bounded : Gates.Bounded (width P code) (gates P M code root world request D) := by
  intro p hp
  rw [length_gates] at hp
  obtain ⟨idx, rfl⟩ : ∃ idx, pos idx = p :=
    ⟨(idxEquiv n k code.impCount D.length).symm ⟨p, hp⟩, by simp [pos]⟩
  rw [gates_pos]
  exact gate_bounded P M code root world request D idx

/-- The typed program of the boundary circuit. -/
noncomputable def program : Program (Fin (width P code)) (gates P M code root world request D).length :=
  Gates.program _ _ (gates_bounded P M code root world request D)

/-- The root position: the final conjunction. -/
def rootIndex (n : ℕ) : Idx n k code.impCount D.length :=
  .inr (.inr (.inr (.inr (.inr ⟨7, by omega⟩))))

theorem pos_rootIndex : pos (rootIndex code D n) = size n k code.impCount D.length - 1 := by
  rw [rootIndex, pos_final]
  simp only [finalBase, size]
  omega

end Bounds

end MinervaOrder.Intuitionistic.Finite.BoundaryCircuit

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_recon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_recon
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_nonlocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_nonlocal
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_edge
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_member
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_final
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gates_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gates_pos
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gates_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.gates_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_rootIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_rootIndex

/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.atomIndex_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.atomIndex_lt
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainEquiv_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainEquiv_val
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.chainGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edgeGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.edgeGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.finalGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.finalGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.length_gates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.length_gates
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.memberGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.memberGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.memberSlotEquiv_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.memberSlotEquiv_val
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocalGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.nonlocalGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_const
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_lt_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.pos_lt_size
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.prevMember_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.prevMember_lt
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.reconGate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.reconGate_bounded
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_lt_recon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_lt_recon
/-- info: 'MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_lt_reconBase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.BoundaryCircuit.valuePos_lt_reconBase
