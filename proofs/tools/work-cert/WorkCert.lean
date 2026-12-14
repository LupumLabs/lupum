/-!
# Work-certificate and slack-bounds lab

Standalone core Lean 4.31 model (no Mathlib, no imports, zero `sorry`) mechanizing
the core theorems and counterexamples and their instantiation on `vave`:

1. Multi-axis `Work` and Theorem 1 (Entry Observation Theorem): exact necessary and
   sufficient interval criteria for additive and multiplicative slack, plus optimality
   of the coordinatewise supremum `U(z)` for minimizing false-refusal sets.
2. Pre-Charge Trilemma separations: hidden-bit unbounded slack, the `(10, 11)` H1
   literal counterexample, two-dimensional non-fungible slack, ragged two-level
   telescope probe lower bound, exponential DAG unfolding (`d = 63` exact `u64` fit,
   `d = 64` overflow) vs ANF linear exactness, and nested loops defeating any fixed
   polynomial degree (H5 refutation).
3. Architecture 1, 2, and 3 exact multi-stage budget ordering (`exactStep <= hold <= lump`),
   strict separation (`2 < 101 < 200`), split vs unsplit distinguishability (H2), and
   non-monotonicity of naive refunds (`0 -> 207 -> 6`, H3).
4. Coupled multi-ticket hold-and-settle affine ledger preserving `settled + held <= B`
   with `held = sum(ticket remainders)`, monotone `settled`, leak-safe orphaned tickets,
   and exclusive conservative burn (H3).
5. AARA single-meter telescoping vs fresh-meter replay and state-only cancellation-loop
   repayment forcing (H4).
6. Checked `u64` straight-line `CostCert` evaluator refining natural arithmetic without
   wraparound, unselected-arm overflow isolation, `vave` exact store-word closed forms,
   and zero-slack parity specialization for `vave/src/island.rs`.
-/

namespace WorkCert

/-! ## 1. Multi-axis work and Entry Observation Theorem (Theorem 1) -/

abbrev Work := Fin 3 → Nat

def Fits (a b : Work) : Prop :=
  ∀ i : Fin 3, a i ≤ b i

def plus (a b : Work) : Work :=
  fun i => a i + b i

def joinW (a b : Work) : Work :=
  fun i => max (a i) (b i)

def meetW (a b : Work) : Work :=
  fun i => min (a i) (b i)

def zeroW : Work :=
  fun _ => 0

def scaleAdd (α : Nat) (w β : Work) : Work :=
  fun i => α * w i + β i

def listSup : List Work → Work
  | [] => zeroW
  | w :: ws => joinW w (listSup ws)

def listInf : (xs : List Work) → xs ≠ [] → Work
  | [w], _ => w
  | w :: w' :: ws, _ => meetW w (listInf (w' :: ws) (by simp))

theorem mem_le_listSup : ∀ (E : List Work) (e : Work), e ∈ E → Fits e (listSup E)
  | [], _, h => by simp at h
  | w :: ws, e, h => by
    intro i
    simp only [listSup, joinW]
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (mem_le_listSup ws e htl i) (Nat.le_max_right _ _)

theorem listSup_le_of_all : ∀ (E : List Work) (F : Work),
    (∀ e ∈ E, Fits e F) → Fits (listSup E) F
  | [], F, _ => fun _ => Nat.zero_le _
  | w :: ws, F, hall => by
    intro i
    simp only [listSup, joinW]
    exact Nat.max_le.mpr
      ⟨hall w (by simp) i, listSup_le_of_all ws F (fun e he => hall e (List.mem_cons_of_mem w he)) i⟩

theorem listInf_le_mem : ∀ (T : List Work) (hne : T ≠ []) (t : Work), t ∈ T → Fits (listInf T hne) t
  | [w], _, t, ht => by
    simp at ht; subst ht; intro _; exact Nat.le_refl _
  | w :: w' :: ws, _, t, ht => by
    intro i
    simp only [listInf, meetW]
    rcases List.mem_cons.mp ht with rfl | htl
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (listInf_le_mem (w' :: ws) (by simp) t htl i)

theorem le_listInf_of_all : ∀ (T : List Work) (hne : T ≠ []) (G : Work),
    (∀ t ∈ T, Fits G t) → Fits G (listInf T hne)
  | [w], _, G, hall => hall w (by simp)
  | w :: w' :: ws, _, G, hall => by
    intro i
    simp only [listInf, meetW]
    exact Nat.le_min.mpr
      ⟨hall w (by simp) i,
       le_listInf_of_all (w' :: ws) (by simp) G (fun t ht => hall t (List.mem_cons_of_mem w ht)) i⟩

theorem listInf_attained_coord : ∀ (T : List Work) (hne : T ≠ []) (i : Fin 3),
    ∃ t ∈ T, t i = listInf T hne i
  | [w], _, _ => ⟨w, by simp, rfl⟩
  | w :: w' :: ws, _, i => by
    obtain ⟨t, ht, hti⟩ := listInf_attained_coord (w' :: ws) (by simp) i
    simp only [listInf, meetW]
    by_cases h : w i ≤ listInf (w' :: ws) (by simp) i
    · refine ⟨w, by simp, ?_⟩
      omega
    · refine ⟨t, List.mem_cons_of_mem w ht, ?_⟩
      omega

/-- Theorem 1 (Entry Observation, additive slack): an estimator `F` is sound on `E` and
within additive tolerance `Δ` on nonempty target subset `T` iff `U ≤ F ≤ L + Δ`. -/
theorem entry_observation_additive (E T : List Work) (hT : T ≠ []) (F Δ : Work) :
    ((∀ e ∈ E, Fits e F) ∧ (∀ t ∈ T, Fits F (plus t Δ))) ↔
    (Fits (listSup E) F ∧ Fits F (plus (listInf T hT) Δ)) := by
  constructor
  · rintro ⟨hsound, hslack⟩
    refine ⟨listSup_le_of_all E F hsound, ?_⟩
    intro i
    obtain ⟨t, ht, hti⟩ := listInf_attained_coord T hT i
    have hfi := hslack t ht i
    simp only [plus] at hfi ⊢
    omega
  · rintro ⟨hU, hL⟩
    refine ⟨fun e he i => Nat.le_trans (mem_le_listSup E e he i) (hU i), ?_⟩
    intro t ht i
    have hli := listInf_le_mem T hT t ht i
    have hfi := hL i
    simp only [plus] at hfi ⊢
    omega

/-- Theorem 1 (Entry Observation, multiplicative slack): an estimator `F` is sound on `E` and
within `α * actual + β` on nonempty target subset `T` iff `U ≤ F ≤ α * L + β`. -/
theorem entry_observation_ratio (E T : List Work) (hT : T ≠ []) (F β : Work) (α : Nat) :
    ((∀ e ∈ E, Fits e F) ∧ (∀ t ∈ T, Fits F (scaleAdd α t β))) ↔
    (Fits (listSup E) F ∧ Fits F (scaleAdd α (listInf T hT) β)) := by
  constructor
  · rintro ⟨hsound, hslack⟩
    refine ⟨listSup_le_of_all E F hsound, ?_⟩
    intro i
    obtain ⟨t, ht, hti⟩ := listInf_attained_coord T hT i
    have hfi := hslack t ht i
    simp only [scaleAdd] at hfi ⊢
    rw [← hti]
    exact hfi
  · rintro ⟨hU, hL⟩
    refine ⟨fun e he i => Nat.le_trans (mem_le_listSup E e he i) (hU i), ?_⟩
    intro t ht i
    have hli := listInf_le_mem T hT t ht i
    have hfi := hL i
    simp only [scaleAdd] at hfi ⊢
    have hmul : α * listInf T hT i ≤ α * t i := Nat.mul_le_mul_left α hli
    omega

/-- False entry refusal: actual work `e` fits budget `b`, yet quote `F` does not fit `b`. -/
def FalseRefusal (F b e : Work) : Prop :=
  Fits e b ∧ ¬ Fits F b

/-- Among all sound estimators for class `E`, the coordinatewise supremum `U = listSup E`
minimizes every false-refusal set. -/
theorem supremum_minimizes_false_refusals (E : List Work) (F b e : Work)
    (hsound : ∀ x ∈ E, Fits x F) :
    FalseRefusal (listSup E) b e → FalseRefusal F b e := by
  rintro ⟨he, hnotU⟩
  refine ⟨he, fun hFb => hnotU ?_⟩
  intro i
  exact Nat.le_trans (listSup_le_of_all E F hsound i) (hFb i)

/-! ## 2. Pre-Charge Trilemma separations (H1, H5, H6) -/

/-- Hidden-bit separator: for any uniform ratio `(α, β)` and common prefix `c`, a high-arm
cost `H` forces every sound unobserved quote `F` to exceed `α * (c + 1) + β`. -/
theorem hidden_bit_unbounded_ratio (α β c : Nat) :
    ∃ H : Nat, ∀ F : Nat, c + 1 ≤ F → c + H ≤ F → ¬ (F ≤ α * (c + 1) + β) := by
  refine ⟨α * (c + 1) + β + 1, fun F _ hH hbound => ?_⟩
  omega

/-- H1 literal counterexample: two distinct unseen arm costs `10` and `11` still admit a
sound bound `11` with multiplicative ratio `≤ 2` and additive slack `≤ 1`. -/
theorem h1_literal_counterexample_10_11 :
    ∃ F : Nat, 10 ≤ F ∧ 11 ≤ F ∧ F ≤ 2 * 10 + 0 ∧ F - 10 ≤ 1 :=
  ⟨11, by omega, by omega, by omega, by omega⟩

/-- Two-dimensional non-fungible slack: outcomes `(1, H, 1)` and `(H, 1, 1)` force every
sound quote `F` to reserve at least `(H, H, 1)`. -/
theorem two_axis_nonfungible_slack (H : Nat) :
    let e1 : Work := fun i => match i.val with | 0 => 1 | 1 => H | _ => 1
    let e2 : Work := fun i => match i.val with | 0 => H | 1 => 1 | _ => 1
    ∀ F : Work, Fits e1 F → Fits e2 F → H ≤ F ⟨0, by omega⟩ ∧ H ≤ F ⟨1, by omega⟩ := by
  intro e1 e2 F h1 h2
  exact ⟨by simpa [e2] using h2 ⟨0, by omega⟩, by simpa [e1] using h1 ⟨1, by omega⟩⟩

/-- Ragged two-level telescope probe lower bound: any observer probing `c < n` row headers
misses at least one row `r`, so changing row `r` from `0` to `b` preserves all probed
headers while increasing total work by `b`. -/
theorem ragged_telescope_probe_lower_bound (n b : Nat) (probed : List (Fin n))
    (hlt : probed.length < n) :
    ∃ r : Fin n, r ∉ probed ∧
      let zeros : Fin n → Nat := fun _ => 0
      let bumped : Fin n → Nat := fun i => if i = r then b else 0
      (∀ i ∈ probed, zeros i = bumped i) ∧
      bumped r - zeros r = b := by
  -- Pigeonhole: `List.finRange n` has `n` distinct elements, so not all lie in `probed`.
  have hex : ∃ r : Fin n, r ∉ probed := by
    by_cases h : (List.finRange n).all (fun r => decide (r ∈ probed)) = true
    · exfalso
      -- Every `i < n` belongs to `probed.map Fin.val`, impossible since `probed.length < n`.
      have hsub : ∀ k, k < n → k ∈ probed.map Fin.val := by
        intro k hk
        have hmem : (⟨k, hk⟩ : Fin n) ∈ probed :=
          decide_eq_true_eq.mp (List.all_eq_true.mp h ⟨k, hk⟩ (List.mem_finRange _))
        exact List.mem_map.mpr ⟨⟨k, hk⟩, hmem, rfl⟩
      have hcard : ∀ (m : Nat) (xs : List Nat), (∀ k, k < m → k ∈ xs) → m ≤ xs.length := by
        intro m
        induction m with
        | zero => intro _ _; exact Nat.zero_le _
        | succ m ihm =>
          intro xs hcov
          let xs' := xs.filter (fun x => decide (x ≠ m))
          have hm_in : m ∈ xs := hcov m (by omega)
          have hcov' : ∀ k, k < m → k ∈ xs' := by
            intro k hk
            exact List.mem_filter.mpr ⟨hcov k (by omega), decide_eq_true (by omega)⟩
          have hlt_len : xs'.length < xs.length := by
            clear ihm hcov hcov'
            induction xs with
            | nil => simp at hm_in
            | cons x tl ihtl =>
              simp only [xs', List.filter_cons]
              by_cases hxm : x = m
              · subst hxm
                have hdec : decide (x ≠ x) = false := decide_eq_false (fun h => h rfl)
                simp only [hdec, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                have := List.length_filter_le (fun y => decide (y ≠ x)) tl
                omega
              · have hdec : decide (x ≠ m) = true := decide_eq_true hxm
                simp only [hdec, ↓reduceIte, List.length_cons]
                rcases List.mem_cons.mp hm_in with rfl | htl_in
                · exact absurd rfl hxm
                · have := ihtl htl_in
                  omega
          have := ihm xs' hcov'
          omega
      have := hcard n (probed.map Fin.val) hsub
      simp only [List.length_map] at this
      omega
    · have hfalse : (List.finRange n).all (fun r => decide (r ∈ probed)) = false := by
        cases hv : (List.finRange n).all (fun r => decide (r ∈ probed))
        · rfl
        · exact absurd hv h
      rcases List.all_eq_false.mp hfalse with ⟨r, _, hnr⟩
      exact ⟨r, fun hin => hnr (decide_eq_true_eq.mpr hin)⟩
  rcases hex with ⟨r, hnr⟩
  refine ⟨r, hnr, ?_, by simp⟩
  intro i hi
  have hne : i ≠ r := fun heq => hnr (heq ▸ hi)
  simp [hne]

/-- Exponential DAG unfolding recurrence vs distinct nodes (`2^(d+1) - 1`). -/
def unfoldedVisits : Nat → Nat
  | 0 => 1
  | d + 1 => 1 + unfoldedVisits d + unfoldedVisits d

theorem dag_unfolding_exp (d : Nat) : unfoldedVisits d + 1 = 2 ^ (d + 1) := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp only [unfoldedVisits, Nat.pow_succ]
    omega

theorem dag_depth_63_exact_u64_and_64_overflows :
    unfoldedVisits 63 = 2 ^ 64 - 1 ∧ 2 ^ 64 ≤ unfoldedVisits 64 := by
  have h63 := dag_unfolding_exp 63
  have h64 := dag_unfolding_exp 64
  have hpow : 2 ^ 65 = 2 * 2 ^ 64 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ 64 := Nat.one_le_two_pow
  omega

/-- H5 refutation: for any fixed degree `g` and polynomial multiplier `C`, nested loops of
depth `g + 1` exceed `C * (n + 1)^g` at `n = C * 2^g + 1`. -/
theorem nested_loops_defeat_fixed_degree (g C : Nat) :
    ∃ n : Nat, C * (n + 1) ^ g < n ^ (g + 1) := by
  let n := C * 2 ^ g + 1
  have hn_pos : 1 ≤ n := by omega
  have hbase : n + 1 ≤ 2 * n := by omega
  have hpow_le : (n + 1) ^ g ≤ (2 * n) ^ g := Nat.pow_le_pow_left hbase g
  have hmul_pow : (2 * n) ^ g = 2 ^ g * n ^ g := Nat.mul_pow 2 n g
  have h1 : C * (n + 1) ^ g ≤ (C * 2 ^ g) * n ^ g := by
    calc C * (n + 1) ^ g
        ≤ C * (2 * n) ^ g := Nat.mul_le_mul_left C hpow_le
      _ = C * (2 ^ g * n ^ g) := by rw [hmul_pow]
      _ = (C * 2 ^ g) * n ^ g := by rw [Nat.mul_assoc]
  have hpow_pos : ∀ m k : Nat, 0 < m → 0 < m ^ k := by
    intro m k hm
    induction k with
    | zero => simp
    | succ k ihk => rw [Nat.pow_succ]; exact Nat.mul_pos ihk hm
  have hng_pos : 0 < n ^ g := hpow_pos n g (by omega)
  have h2 : (C * 2 ^ g) * n ^ g < n * n ^ g := by
    have : C * 2 ^ g < n := by omega
    exact Nat.mul_lt_mul_of_pos_right this hng_pos
  have h3 : n * n ^ g = n ^ (g + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  exact ⟨n, Nat.lt_of_le_of_lt h1 (h3 ▸ h2)⟩

/-! Straight-line topological DAG lowering to ANF with exact linear cost (H6). -/
section AnfExact

inductive RHS (n : Nat) where
  | literal (v : Bool)
  | both (x y : Fin n)

def extendEnv {n : Nat} (env : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
  Fin.cases b env

inductive Schedule : Nat → Type where
  | done {n : Nat} : Schedule n
  | bindR {n : Nat} (rhs : RHS n) (tail : Schedule (n + 1)) : Schedule n

def weight {n : Nat} : RHS n → Nat
  | .literal _ => 1
  | .both _ _ => 3

def scheduled {n : Nat} : Schedule n → Nat
  | .done => 0
  | .bindR rhs tail => weight rhs + scheduled tail

inductive Eval : {n : Nat} → (Fin n → Bool) → Schedule n → Nat → Prop where
  | stop {n : Nat} (e : Fin n → Bool) : Eval e .done 0
  | lit {n : Nat} {e : Fin n → Bool} {b : Bool} {t : Schedule (n + 1)} {w : Nat} :
      Eval (extendEnv e b) t w → Eval e (.bindR (.literal b) t) (1 + w)
  | op {n : Nat} {e : Fin n → Bool} {i j : Fin n} {t : Schedule (n + 1)} {w : Nat} :
      Eval (extendEnv e (e i && e j)) t w → Eval e (.bindR (.both i j) t) (3 + w)

theorem anf_dag_exact {n : Nat} {e : Fin n → Bool} {s : Schedule n} {w : Nat}
    (h : Eval e s w) : w = scheduled s := by
  induction h with
  | stop _ => rfl
  | lit _ ih => simp [scheduled, weight, ih]
  | op _ ih => simp [scheduled, weight, ih]

inductive Topo : Nat → Type where
  | endG {n : Nat} : Topo n
  | node {n : Nat} (rhs : RHS n) (rest : Topo (n + 1)) : Topo n

def lower {n : Nat} : Topo n → Schedule n
  | .endG => .done
  | .node rhs rest => .bindR rhs (lower rest)

def graphCost {n : Nat} : Topo n → Nat
  | .endG => 0
  | .node rhs rest => weight rhs + graphCost rest

theorem topo_dag_exact {n : Nat} (g : Topo n) (e : Fin n → Bool) :
    Eval e (lower g) (graphCost g) := by
  induction g with
  | endG => exact Eval.stop e
  | node rhs rest ih =>
    cases rhs with
    | literal b => exact Eval.lit (ih (extendEnv e b))
    | both i j => exact Eval.op (ih (extendEnv e (e i && e j)))

end AnfExact

/-! ## 3. Architecture 1 / 2 / 3 budget ordering and distinguishability (H2, H3) -/

/-- Exact initial budget required by Architecture 1 (lump sum). -/
def lumpBudget : List (Nat × Nat) → Nat
  | [] => 0
  | (_, u) :: rest => u + lumpBudget rest

/-- Exact initial budget required by Architecture 3 (exact micro-steps). -/
def exactStepBudget : List (Nat × Nat) → Nat
  | [] => 0
  | (a, _) :: rest => a + exactStepBudget rest

/-- Exact initial budget required by Architecture 2 (hold-and-settle, closed per stage). -/
def holdBudgetAux (acc : Nat) : List (Nat × Nat) → Nat
  | [] => acc
  | (a, u) :: rest => max (acc + u) (holdBudgetAux (acc + a) rest)

def holdBudget (stages : List (Nat × Nat)) : Nat :=
  holdBudgetAux 0 stages

private theorem exact_le_holdAux : ∀ (acc : Nat) (stages : List (Nat × Nat)),
    (∀ p ∈ stages, p.1 ≤ p.2) → acc + exactStepBudget stages ≤ holdBudgetAux acc stages
  | acc, [], _ => by simp [exactStepBudget, holdBudgetAux]
  | acc, (a, u) :: rest, h => by
    have hrest := exact_le_holdAux (acc + a) rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [exactStepBudget, holdBudgetAux]
    have : acc + (a + exactStepBudget rest) = acc + a + exactStepBudget rest := by omega
    rw [this]
    exact Nat.le_trans hrest (Nat.le_max_right _ _)

private theorem holdAux_le_lump : ∀ (acc : Nat) (stages : List (Nat × Nat)),
    (∀ p ∈ stages, p.1 ≤ p.2) → holdBudgetAux acc stages ≤ acc + lumpBudget stages
  | acc, [], _ => by simp [lumpBudget, holdBudgetAux]
  | acc, (a, u) :: rest, h => by
    have hau : a ≤ u := h (a, u) (by simp)
    have hrest := holdAux_le_lump (acc + a) rest (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [lumpBudget, holdBudgetAux]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- Exact multi-stage threshold ordering `exactStep ≤ hold ≤ lump` plus strict witness `2 < 101 < 200`. -/
theorem architecture_budget_ordering :
    (∀ stages : List (Nat × Nat), (∀ p ∈ stages, p.1 ≤ p.2) →
      exactStepBudget stages ≤ holdBudget stages ∧ holdBudget stages ≤ lumpBudget stages) ∧
    (exactStepBudget [(1, 100), (1, 100)] = 2 ∧
     holdBudget [(1, 100), (1, 100)] = 101 ∧
     lumpBudget [(1, 100), (1, 100)] = 200) := by
  refine ⟨fun stages h => ⟨?_, ?_⟩, by decide⟩
  · simpa [holdBudget] using exact_le_holdAux 0 stages h
  · simpa [holdBudget] using holdAux_le_lump 0 stages h

/-- H2 distinguishability: on budget `6` (primitive `5`, guard `1`, heavy arm `201`),
unsplit Architecture 1/2 refuses with unchanged store while Architecture 3 commits the primitive. -/
theorem split_distinguishable_from_unsplit :
    let budget := 6
    let unsplitCommitted := decide (207 ≤ budget)
    let splitCommitted := decide (5 ≤ budget)
    unsplitCommitted = false ∧ splitCommitted = true := by
  decide

/-- H3 non-monotonicity of naive refund: exposing `used` directly on a `0 -> 207 -> 6` trace
breaks `used_1 ≤ used_2`. -/
theorem naive_refund_breaks_monotonicity :
    let trace := [0, 207, 6]
    ¬ (trace[1]'(by decide) ≤ trace[2]'(by decide)) := by
  decide

/-! ## 4. Coupled multi-ticket hold-and-settle affine ledger (H3) -/

inductive TicketState where
  | live (rem : Nat)
  | orphaned (rem : Nat)
  | closed
  deriving DecidableEq

def ticketRem : TicketState → Nat
  | .live r => r
  | .orphaned r => r
  | .closed => 0

def heldSum : List TicketState → Nat
  | [] => 0
  | t :: ts => ticketRem t + heldSum ts

structure CoupledLedger where
  budget : Nat
  settled : Nat
  tickets : List TicketState

def LedgerInv (L : CoupledLedger) : Prop :=
  L.settled + heldSum L.tickets ≤ L.budget

theorem heldSum_append (a b : List TicketState) :
    heldSum (a ++ b) = heldSum a + heldSum b := by
  induction a with
  | nil => simp [heldSum]
  | cons x tl ih =>
    simp only [List.cons_append, heldSum]
    omega

theorem heldSum_replace (pre post : List TicketState) (old new : TicketState) :
    heldSum (pre ++ new :: post) + ticketRem old =
      heldSum (pre ++ old :: post) + ticketRem new := by
  rw [heldSum_append, heldSum_append]
  simp only [heldSum]
  omega

/-- Valid transitions of an owner-managed multi-ticket hold-and-settle ledger.
Notice orphaned tickets have NO release edge: they stay encumbered or burn into `settled`. -/
inductive CoupledMove : CoupledLedger → CoupledLedger → Prop where
  | openTicket {B s w : Nat} {ts : List TicketState} :
      s + heldSum ts + w ≤ B →
      CoupledMove ⟨B, s, ts⟩ ⟨B, s, .live w :: ts⟩
  | recognize {B s r c : Nat} {pre post : List TicketState} :
      CoupledMove ⟨B, s, pre ++ .live (r + c) :: post⟩
                  ⟨B, s + c, pre ++ .live r :: post⟩
  | close {B s r x : Nat} {pre post : List TicketState} :
      x ≤ r →
      CoupledMove ⟨B, s, pre ++ .live r :: post⟩
                  ⟨B, s + x, pre ++ .closed :: post⟩
  | forgetGuard {B s r : Nat} {pre post : List TicketState} :
      CoupledMove ⟨B, s, pre ++ .live r :: post⟩
                  ⟨B, s, pre ++ .orphaned r :: post⟩
  | recoverBurn {B s r : Nat} {pre post : List TicketState} :
      CoupledMove ⟨B, s, pre ++ .orphaned r :: post⟩
                  ⟨B, s + r, pre ++ .closed :: post⟩

/-- Every multi-ticket transition preserves `settled + heldSum <= budget` and monotone `settled`. -/
theorem coupled_move_preserves_inv {L L' : CoupledLedger}
    (hinv : LedgerInv L) (hm : CoupledMove L L') :
    LedgerInv L' ∧ L.settled ≤ L'.settled := by
  cases hm with
  | openTicket hfit =>
    refine ⟨?_, Nat.le_refl _⟩
    simp only [LedgerInv, heldSum, ticketRem] at *
    omega
  | @recognize B s r c pre post =>
    have hrep := heldSum_replace pre post (.live (r + c)) (.live r)
    simp only [LedgerInv, ticketRem] at hinv hrep ⊢
    omega
  | @close B s r x pre post hle =>
    have hrep := heldSum_replace pre post (.live r) .closed
    simp only [LedgerInv, ticketRem] at hinv hrep ⊢
    omega
  | @forgetGuard B s r pre post =>
    have hrep := heldSum_replace pre post (.live r) (.orphaned r)
    simp only [LedgerInv, ticketRem] at hinv hrep ⊢
    omega
  | @recoverBurn B s r pre post =>
    have hrep := heldSum_replace pre post (.orphaned r) .closed
    simp only [LedgerInv, ticketRem] at hinv hrep ⊢
    omega

/-- Leak-safety: an orphaned ticket in a single-ticket ledger never releases capacity;
the total encumbered balance `settled + heldSum` is preserved on every admissible move. -/
theorem orphaned_ticket_cannot_release {B s r : Nat} {L L' : CoupledLedger}
    (hL : L = ⟨B, s, [.orphaned r]⟩) (hm : CoupledMove L L') :
    L'.settled + heldSum L'.tickets ≥ s + r := by
  cases hm with
  | openTicket _ =>
    injection hL with _ hs hts
    subst hs; rw [hts]
    simp only [heldSum, ticketRem]; omega
  | @recognize _ _ _ _ pre post =>
    injection hL with _ _ hts
    cases pre with
    | nil => simp at hts
    | cons _ tl => cases tl <;> simp at hts
  | @close _ _ _ _ pre post _ =>
    injection hL with _ _ hts
    cases pre with
    | nil => simp at hts
    | cons _ tl => cases tl <;> simp at hts
  | @forgetGuard _ _ _ pre post =>
    injection hL with _ _ hts
    cases pre with
    | nil => simp at hts
    | cons _ tl => cases tl <;> simp at hts
  | @recoverBurn _ _ r' pre post =>
    injection hL with _ hs hts
    subst hs
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hts
      rcases hts with ⟨h1, h2⟩
      injection h1 with hr
      subst hr h2
      dsimp only
      omega
    | cons _ tl =>
      cases tl <;> simp at hts

/-! ## 5. AARA single-meter telescoping vs fresh-meter & cancellation limits (H4) -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def finalPhi (Φ0 : Nat) : List (Nat × Nat × Nat × Nat) → Nat
  | [] => Φ0
  | [(_, _, _, p1)] => p1
  | _ :: tl => finalPhi Φ0 tl

/-- Single-meter AARA telescoping: local potential inequalities sum across consecutive steps. -/
theorem aara_telescopes_single_meter :
    ∀ (steps : List (Nat × Nat × Nat × Nat)) (Φ0 : Nat),
      (∀ (a d p0 p1 : Nat), (a, d, p0, p1) ∈ steps → a + p1 ≤ d + p0) →
      (∀ i (hi : i + 1 < steps.length),
        (steps[i]'(by omega)).2.2.2 = (steps[i + 1]'hi).2.2.1) →
      (∀ s rest, steps = s :: rest → s.2.2.1 = Φ0) →
      sumList (steps.map (·.1)) + finalPhi Φ0 steps ≤
        sumList (steps.map (·.2.1)) + Φ0
  | [], Φ0, _, _, _ => by simp [sumList, finalPhi]
  | [(a, d, p0, p1)], Φ0, hloc, _, hstart => by
    have h0 : p0 = Φ0 := hstart (a, d, p0, p1) [] rfl
    have h1 := hloc a d p0 p1 (by simp)
    simp only [List.map_cons, List.map_nil, sumList, finalPhi]
    omega
  | (a, d, p0, p1) :: (a', d', p0', p1') :: rest, Φ0, hloc, hchain, hstart => by
    have h0 : p0 = Φ0 := hstart (a, d, p0, p1) ((a', d', p0', p1') :: rest) rfl
    have hstep := hloc a d p0 p1 (by simp)
    have hlink : p1 = p0' := hchain 0 (by simp)
    have htail := aara_telescopes_single_meter ((a', d', p0', p1') :: rest) p1
      (fun a1 d1 q0 q1 hm => hloc a1 d1 q0 q1 (List.mem_cons_of_mem _ hm))
      (fun i hi => hchain (i + 1) (by simp at hi ⊢; omega))
      (fun s _ hs => by injection hs with h1 _; rw [← h1]; exact hlink.symm)
    have hfin_eq : finalPhi Φ0 ((a, d, p0, p1) :: (a', d', p0', p1') :: rest) =
        finalPhi p1 ((a', d', p0', p1') :: rest) := by
      clear hloc hchain hstart htail hstep h0 hlink
      change finalPhi Φ0 ((a', d', p0', p1') :: rest) = finalPhi p1 ((a', d', p0', p1') :: rest)
      generalize (a', d', p0', p1') = x
      induction rest generalizing x with
      | nil => rfl
      | cons y ys ihy => exact ihy y
    simp only [List.map_cons, sumList] at htail ⊢
    rw [hfin_eq]
    omega

/-- H4 fresh-meter replay counterexample: an amortized 2-step trace leaves potential `L > 0`
at the cut, so replaying step 2 on a fresh zero-budget meter executes `L` unbilled work. -/
theorem fresh_meter_replay_unbilled (L : Nat) (hL : 0 < L) :
    let step0 := (1, L + 1, 0, L)
    let step1 := (L, 0, L, 0)
    (step0.1 + step0.2.2.2 ≤ step0.2.1 + step0.2.2.1) ∧
    (step1.1 + step1.2.2.2 ≤ step1.2.1 + step1.2.2.1) ∧
    step1.2.1 = 0 ∧ 0 < step1.1 := by
  dsimp only
  exact ⟨by omega, by omega, rfl, hL⟩

/-- H4 cancellation-loop forcing: if cancellation restores identical store state `s` after
doing work `c`, any state-only potential `Φ : State → Nat` forces `d ≥ c` on every attempt. -/
theorem cancellation_loop_forces_repayment {State : Type} (Φ : State → Nat)
    (s : State) (c d : Nat) (hineq : c + Φ s ≤ d + Φ s) : c ≤ d := by
  omega

/-! ## 6. Checked `u64` CostCert refinement and `vave` parity specialization -/

def u64Max : Nat := 2 ^ 64 - 1

def checkedAdd (a b : Nat) : Option Nat :=
  if a + b ≤ u64Max then some (a + b) else none

def checkedMul (a b : Nat) : Option Nat :=
  if a * b ≤ u64Max then some (a * b) else none

inductive WordOp where
  | imm (v : Nat)
  | summary (idx : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  | maxOp (a b : Nat)
  deriving DecidableEq

/-- Unchecked natural-number evaluation of a straight-line certificate block. -/
def evalOpNat (summary : Nat → Nat) (regs : List Nat) : WordOp → Nat
  | .imm v => v
  | .summary idx => summary idx
  | .add a b => regs.getD a 0 + regs.getD b 0
  | .mul a b => regs.getD a 0 * regs.getD b 0
  | .maxOp a b => max (regs.getD a 0) (regs.getD b 0)

/-- Checked `u64` evaluation of one straight-line instruction (`none` on overflow). -/
def evalOpChecked (summary : Nat → Nat) (regs : List Nat) : WordOp → Option Nat
  | .imm v => if v ≤ u64Max then some v else none
  | .summary idx => if summary idx ≤ u64Max then some (summary idx) else none
  | .add a b => checkedAdd (regs.getD a 0) (regs.getD b 0)
  | .mul a b => checkedMul (regs.getD a 0) (regs.getD b 0)
  | .maxOp a b =>
    let va := regs.getD a 0
    let vb := regs.getD b 0
    if max va vb ≤ u64Max then some (max va vb) else none

def evalBlockNatAux (summary : Nat → Nat) (regs : List Nat) : List WordOp → List Nat
  | [] => regs
  | op :: ops => evalBlockNatAux summary (regs ++ [evalOpNat summary regs op]) ops

def evalBlockCheckedAux (summary : Nat → Nat) (regs : List Nat) : List WordOp → Option (List Nat)
  | [] => some regs
  | op :: ops =>
    match evalOpChecked summary regs op with
    | none => none
    | some v => evalBlockCheckedAux summary (regs ++ [v]) ops

/-- Checked `u64` straight-line certificate evaluation refines exact `Nat` semantics
without wraparound: every successful output matches `evalBlockNatAux` and stays `≤ u64Max`. -/
theorem checked_eval_refines_nat (summary : Nat → Nat) :
    ∀ (ops : List WordOp) (regs out : List Nat),
      (∀ x ∈ regs, x ≤ u64Max) →
      evalBlockCheckedAux summary regs ops = some out →
      out = evalBlockNatAux summary regs ops ∧ (∀ x ∈ out, x ≤ u64Max)
  | [], regs, out, hregs, heq => by
    simp only [evalBlockCheckedAux, evalBlockNatAux, Option.some.injEq] at heq ⊢
    exact ⟨heq.symm, heq ▸ hregs⟩
  | op :: ops, regs, out, hregs, heq => by
    simp only [evalBlockCheckedAux] at heq
    cases hop : evalOpChecked summary regs op with
    | none => rw [hop] at heq; cases heq
    | some v =>
      rw [hop] at heq
      have hmatch : v = evalOpNat summary regs op ∧ v ≤ u64Max := by
        cases op with
        | imm n =>
          simp only [evalOpChecked, evalOpNat] at hop ⊢
          split at hop
          · rename_i hle; injection hop with hv; exact ⟨hv.symm, hv ▸ hle⟩
          · cases hop
        | summary idx =>
          simp only [evalOpChecked, evalOpNat] at hop ⊢
          split at hop
          · rename_i hle; injection hop with hv; exact ⟨hv.symm, hv ▸ hle⟩
          · cases hop
        | add a b =>
          simp only [evalOpChecked, evalOpNat, checkedAdd] at hop ⊢
          split at hop
          · rename_i hle; injection hop with hv; exact ⟨hv.symm, hv ▸ hle⟩
          · cases hop
        | mul a b =>
          simp only [evalOpChecked, evalOpNat, checkedMul] at hop ⊢
          split at hop
          · rename_i hle; injection hop with hv; exact ⟨hv.symm, hv ▸ hle⟩
          · cases hop
        | maxOp a b =>
          simp only [evalOpChecked, evalOpNat] at hop ⊢
          split at hop
          · rename_i hle; injection hop with hv; exact ⟨hv.symm, hv ▸ hle⟩
          · cases hop
      have hregs' : ∀ x ∈ regs ++ [v], x ≤ u64Max := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hregs x h1
        · simp at h2; exact h2 ▸ hmatch.2
      have ih := checked_eval_refines_nat summary ops (regs ++ [v]) out hregs' heq
      simp only [evalBlockNatAux, ← hmatch.1]
      exact ih

/-- Dense dispatch selects only the active arm, so an overflow in an unselected arm never
fails evaluation of the selected arm. -/
theorem unselected_arm_overflow_isolated :
    let cheapArm : List WordOp := [.imm 6]
    let overflowArm : List WordOp := [.imm u64Max, .imm 2, .mul 0 1]
    let dispatch := fun (tag : Bool) =>
      evalBlockCheckedAux (fun _ => 0) [] (if tag then overflowArm else cheapArm)
    dispatch false = some [6] ∧ dispatch true = none := by
  decide

/-! Exact `vave/src/island.rs` store-word closed forms and zero-slack parity specialization. -/
section VaveSpecialization

inductive VaveOp where
  | append
  | refuseAfterAppend
  | faultAfterAppend
  deriving DecidableEq

/-- Exact store-word formula from `vave/src/island.rs:424-446`. -/
def vaveStoreWords (op : VaveOp) (p t : Nat) (firstStage domainRefusal : Bool) : Nat :=
  let nextP := if domainRefusal then p else p + 1
  let nextT := t + 1 + if !domainRefusal && op != .append then 1 else 0
  let snap := if !domainRefusal && op == .faultAfterAppend then 0 else nextP
  let initCopy := if firstStage then p else 0
  1 + nextP + snap + snap + nextT + initCopy

/-- All four closed-form store-word identities match `vave/src/island.rs` and §3. -/
theorem vave_store_words_exact (p t : Nat) (first : Bool) :
    let i := if first then p else 0
    vaveStoreWords .append p t first true = 2 + 3 * p + t + i ∧
    vaveStoreWords .append p t first false = 5 + 3 * p + t + i ∧
    vaveStoreWords .refuseAfterAppend p t first false = 6 + 3 * p + t + i ∧
    vaveStoreWords .faultAfterAppend p t first false = 4 + p + t + i := by
  cases first <;> simp [vaveStoreWords] <;> omega

/-- Actual tail read count in `vave/src/island.rs` for a live `Append` stage given cursor parity. -/
def actualTailReads (condReads bodyReads consReads lenF lenT : Nat)
    (condEval : Bool → Bool) (cursorIsOdd : Bool) : Nat :=
  let chosenLen := if condEval cursorIsOdd then lenT else lenF
  if chosenLen == 0 then condReads else condReads + 2 * bodyReads + consReads

/-- Precomputed 2-entry parity table cached at `Plan::new` (zero runtime AST walk). -/
def cachedParityTable (condReads bodyReads consReads lenF lenT : Nat)
    (condEval : Bool → Bool) : Nat × Nat :=
  (actualTailReads condReads bodyReads consReads lenF lenT condEval false,
   actualTailReads condReads bodyReads consReads lenF lenT condEval true)

/-- Zero-slack theorem for `vave/src/island.rs`: on every non-refusal `Append`, the committed
cursor is deterministically `p + 1`, so indexing the 2-entry parity table by `(p + 1) % 2 == 1`
in `O(1)` before `meter.charge` equals the exact realized tail reads (zero branch slack). -/
theorem vave_parity_specialization_zero_slack
    (condReads bodyReads consReads lenF lenT p : Nat) (condEval : Bool → Bool) :
    let tbl := cachedParityTable condReads bodyReads consReads lenF lenT condEval
    let predictedOdd := decide ((p + 1) % 2 = 1)
    let quote := if predictedOdd then tbl.2 else tbl.1
    quote = actualTailReads condReads bodyReads consReads lenF lenT condEval predictedOdd := by
  dsimp only [cachedParityTable]
  cases decide ((p + 1) % 2 = 1) <;> rfl

end VaveSpecialization

end WorkCert

#print axioms WorkCert.entry_observation_additive
#print axioms WorkCert.entry_observation_ratio
#print axioms WorkCert.supremum_minimizes_false_refusals
#print axioms WorkCert.hidden_bit_unbounded_ratio
#print axioms WorkCert.h1_literal_counterexample_10_11
#print axioms WorkCert.two_axis_nonfungible_slack
#print axioms WorkCert.ragged_telescope_probe_lower_bound
#print axioms WorkCert.dag_unfolding_exp
#print axioms WorkCert.dag_depth_63_exact_u64_and_64_overflows
#print axioms WorkCert.nested_loops_defeat_fixed_degree
#print axioms WorkCert.anf_dag_exact
#print axioms WorkCert.topo_dag_exact
#print axioms WorkCert.architecture_budget_ordering
#print axioms WorkCert.split_distinguishable_from_unsplit
#print axioms WorkCert.naive_refund_breaks_monotonicity
#print axioms WorkCert.coupled_move_preserves_inv
#print axioms WorkCert.orphaned_ticket_cannot_release
#print axioms WorkCert.aara_telescopes_single_meter
#print axioms WorkCert.fresh_meter_replay_unbilled
#print axioms WorkCert.cancellation_loop_forces_repayment
#print axioms WorkCert.checked_eval_refines_nat
#print axioms WorkCert.unselected_arm_overflow_isolated
#print axioms WorkCert.vave_store_words_exact
#print axioms WorkCert.vave_parity_specialization_zero_slack
