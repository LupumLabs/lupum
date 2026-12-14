import Minerva.Affect.Trajectory

/-!
# Obstructions for one renewed owner under declared parity

This module pins the countermodels (report lines 118-181), the positive memory theorem
D8 and its positive control (lines 410-432), and the hidden-initializer correction
(report lines 210-246). The model is finite in control and has one affine owner. Each accepted
append renews the owner.

* The model. A hidden initial length `n : Nat`. A request at stage `d` (the number of delivered
  successes) gets one provider response `Resp`: success, survivor refusal, fault or pre-commit
  stop. A success appends the factor `use`, renews the owner to generation `d + 1` and delivers
  the declared parity `par (n + d + 1)`. A survivor refusal returns the current owner and adds
  no factor. A fault commits the factor and returns no owner. A pre-commit stop adds no factor
  and returns no owner. `Answer`: tag, literal word and returned owner generation (counted from
  the root). The root and the ordinary reply are constant; the renewal transition is fixed.
* `Prov α`: a deterministic provider, a response for each request path of successes and each
  next argument. Responses read the stage and the path, not `n`, so every domain here is
  invariant under `n ↦ n + 2`. `Ctl α`: a decision table on the delivered parity history (the
  delivered-only class). `go`, `run`: the evaluator with the append bound (K = 2 for `run`).
  A `Family` can read `n`; `Realizes c f`: the table `c` gives `f` at every `n` and provider.
* D1 (`d1_no_later_stop`, `d1_markers_agree`, `d1_marker_basis_fails`): stage 1 permits success
  only. `tShort` and `tLong` agree on every legal stop provider, and the normal base separates
  them. So agreement on all legal markers does not give equal families.
* D2 (`d2_no_coded_frontier`, `d2_choice_invisible`, `d2_needs_legality`): stage 1 has one mode
  for all arguments. Each mode exists after each first success; the mixed frontier is illegal;
  for every finite list of legal providers the code columns of `a` and `b` are equal.
* D3 (`d3_diagonal`, `d3_no_finite_suite`, `d3_bounded_false`): for each finite set `F` of
  lengths, `famC N` with `N ∉ F` agrees with `famG` on `F`, differs at `N`, and the delivered
  histories at `N` and `N + 2` are equal. So no acceptance predicate that reads answers only at
  `F` selects the realizable families. A bound on `N` is caught by a finite suite.
* (`hiddenInit_realizes_CN`, `delivered_only_excludes_CN`, `fixedRoot_excludes_CN`,
  `twoState_fixedRoot_false`): one two-state graph, with the initial state `short` if and only
  if `n = N`, realizes `famC N` for each `N`. No table and no machine with a fixed initial state
  realizes it. The state count is not what reads `n`.
* D8 (`recon_hist`, `d8_immediate_memory`): on the isolated chain with increment one, each
  history table has an equal table on (stage, latest parity), by `p_r = p_d xor par (d - r)`,
  at every bound. `earlier_parity_positive_control`: at bound 3 the earlier-parity reader has
  the family of an immediate reader; `latest_mutant_separated`: a reader of the latest parity
  without the negation is separated.

Non-claims. R1 pins the abstract models of the reports. At the production store the committing
stops are operations that the controller selects; R2 uses the store semantics.
There is no Lemma D4, no D5 iff, no R2 membership theorem, no composition, no interference
and no Rust. Providers are deterministic. The answer object is not `T`.
-/

namespace Minerva.Affect.TrajectoryRenewal

/-! ## Responses, answers and the evaluator -/

/-- Provider responses at one entered request. -/
inductive Resp
  | normal
  | survivor
  | fault
  | stop
  deriving DecidableEq, Repr

/-- Completed-answer tags. -/
inductive Tag
  | ret
  | survivor
  | fault
  | stop
  deriving DecidableEq, Repr

/-- The one committed factor `use(resource)`. -/
inductive Factor
  | use
  deriving DecidableEq, Repr

/-- A completed answer: tag, literal word, returned owner generation. -/
structure Answer where
  tag : Tag
  word : List Factor
  owner : Option Nat
  deriving DecidableEq, Repr

/-- The declared parity of a prefix length. -/
def par (m : Nat) : Bool := m % 2 == 1

/-- Canonical return after `d` successes. -/
def retAt (d : Nat) : Answer := ⟨.ret, List.replicate d .use, some d⟩

/-- The abnormal answer at stage `d`. -/
def stopAt : Resp → Nat → Answer
  | .normal, d => retAt d
  | .survivor, d => ⟨.survivor, List.replicate d .use, some d⟩
  | .fault, d => ⟨.fault, List.replicate (d + 1) .use, none⟩
  | .stop, d => ⟨.stop, List.replicate d .use, none⟩

/-- A deterministic provider: a response for each success path and next argument. -/
abbrev Prov (α : Type) := List α → α → Resp

/-- A delivered-only controller: a decision table on the delivered parity history. -/
abbrev Ctl (α : Type) := List Bool → Option α

/-- A candidate family; it can read the hidden length. -/
abbrev Family (α : Type) := Nat → Prov α → Answer

/-- The evaluator with fuel `k`, success path `args` and delivered history `h`. -/
def go {α : Type} (c : Ctl α) (Φ : Prov α) (n : Nat) : Nat → List α → List Bool → Answer
  | 0, args, _ => retAt args.length
  | k + 1, args, h =>
    match c h with
    | none => retAt args.length
    | some x =>
      match Φ args x with
      | .normal => go c Φ n k (args ++ [x]) (h ++ [par (n + args.length + 1)])
      | r => stopAt r args.length

/-- The run at the append bound 2. -/
def run {α : Type} (c : Ctl α) (n : Nat) (Φ : Prov α) : Answer := go c Φ n 2 [] []

/-- The table `c` realizes the family `f`. -/
def Realizes {α : Type} (c : Ctl α) (f : Family α) : Prop := ∀ n Φ, run c n Φ = f n Φ

/-- The all-normal provider. -/
def allNormal {α : Type} : Prov α := fun _ _ => .normal

/-- The delivered parity history after `d` successes from length `n`. -/
def hist (n d : Nat) : List Bool := (List.range d).map (fun i => par (n + i + 1))

theorem par_succ (m : Nat) : par (m + 1) = !par m := by
  unfold par
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [show (m + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (m + 1) % 2 = 0 by omega, h]; rfl

theorem par_add (a b : Nat) : par (a + b) = xor (par a) (par b) := by
  induction b with
  | zero => cases par a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc, par_succ, par_succ, ih]
    cases par a <;> cases par b <;> rfl

theorem par_add_two (m : Nat) : par (m + 2) = par m := by
  rw [par_add]; cases par m <;> rfl

theorem hist_add_two (n d : Nat) : hist (n + 2) d = hist n d := by
  unfold hist
  refine List.map_congr_left (fun i _ => ?_)
  rw [show n + 2 + i + 1 = (n + i + 1) + 2 by omega, par_add_two]

/-! ## D1: a renewed state with no legal stop -/

/-- One request, then return. -/
def tShort : Ctl Unit
  | [] => some ()
  | _ => none

/-- Two requests, then return. -/
def tLong : Ctl Unit
  | [] => some ()
  | [_] => some ()
  | _ => none

/-- D1: stage 1 permits success only; stage 0 permits every response. -/
def LegalD1 (Φ : Prov Unit) : Prop := ∀ x y, Φ [x] y = .normal

/-- A D1 marker experiment: a legal provider with a stop at some stage. -/
def MarkerD1 (Φ : Prov Unit) : Prop :=
  LegalD1 Φ ∧ (Φ [] () ≠ .normal ∨ Φ [()] () ≠ .normal)

theorem d1_no_later_stop :
    LegalD1 allNormal ∧
    (¬ ∃ Φ, LegalD1 Φ ∧ Φ [()] () ≠ .normal) ∧
    (∀ n Φ, LegalD1 Φ → Φ [] () ≠ .normal → run tShort n Φ = run tLong n Φ) ∧
    (∀ n, run tShort n allNormal ≠ run tLong n allNormal) := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  · rintro ⟨Φ, hΦ, h⟩; exact h (hΦ () ())
  · intro n Φ _ h
    revert h
    simp only [run, go, tShort, tLong]
    cases Φ [] () <;> simp
  · intro n
    simp [run, go, tShort, tLong, allNormal, retAt]

theorem d1_markers_agree (n : Nat) (Φ : Prov Unit) (h : MarkerD1 Φ) :
    run tShort n Φ = run tLong n Φ := by
  rcases h with ⟨hΦ, h | h⟩
  · exact d1_no_later_stop.2.2.1 n Φ hΦ h
  · exact absurd (hΦ () ()) h

theorem d1_marker_basis_fails :
    ¬ ∀ c c' : Ctl Unit, (∀ n Φ, MarkerD1 Φ → run c n Φ = run c' n Φ) →
      ∀ n Φ, LegalD1 Φ → run c n Φ = run c' n Φ := fun H =>
  d1_no_later_stop.2.2.2 0
    (H tShort tLong d1_markers_agree 0 allNormal d1_no_later_stop.1)

/-! ## D2: pointwise extension without a coded frontier -/

/-- The two request arguments. -/
inductive Arg
  | a
  | b
  deriving DecidableEq, Repr

/-- D2: one mode for all arguments at stage 1, and that mode is success, refusal or fault. -/
def LegalD2 (Φ : Prov Arg) : Prop :=
  (∀ x y, Φ [x] y = Φ [x] .a) ∧ ∀ x, Φ [x] .a ≠ .stop

/-- Success at stage 0, mode `r` at stage 1. -/
def modeProv (r : Resp) : Prov Arg
  | [], _ => .normal
  | _, _ => r

/-- The mixed frontier: `a` refuses, `b` faults. -/
def mixed : Prov Arg
  | [], _ => .normal
  | _, .a => .survivor
  | _, .b => .fault

/-- Request `a`, then `a`. -/
def pickA : Ctl Arg
  | [] => some .a
  | [_] => some .a
  | _ => none

/-- Request `a`, then `b`. -/
def pickB : Ctl Arg
  | [] => some .a
  | [_] => some .b
  | _ => none

theorem d2_no_coded_frontier :
    (∀ x r, r ≠ .stop →
      LegalD2 (modeProv r) ∧ modeProv r [] x = .normal ∧ ∀ y, modeProv r [x] y = r) ∧
    (∀ x, ¬ ∃ Φ, LegalD2 Φ ∧ Φ [x] .a = .survivor ∧ Φ [x] .b = .fault) ∧
    (∀ x (cols : List (Prov Arg)), (∀ Φ ∈ cols, LegalD2 Φ) →
      cols.map (fun Φ => Φ [x] .a) = cols.map (fun Φ => Φ [x] .b)) := by
  refine ⟨fun x r hr => ⟨⟨fun _ _ => rfl, fun _ => hr⟩, rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro x ⟨Φ, hΦ, ha, hb⟩
    rw [hΦ.1 x .b, ha] at hb; cases hb
  · intro x cols h
    exact List.map_congr_left (fun Φ hm => ((h Φ hm).1 x .b).symm)

theorem d2_choice_invisible (n : Nat) (Φ : Prov Arg) (h : LegalD2 Φ) :
    run pickA n Φ = run pickB n Φ := by
  simp only [run, go, pickA, pickB, List.nil_append, List.length_nil, Nat.add_zero]
  rw [h.1 .a .b]
  rfl

theorem d2_needs_legality :
    ¬ LegalD2 mixed ∧ run pickA 0 mixed ≠ run pickB 0 mixed := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.1 .a .b; simp [mixed] at this
  · simp [run, go, pickA, pickB, mixed, stopAt]

/-! ## D3: the diagonal over Nat -/

/-- The admitted family `G`: `tLong` at every length. -/
def famG : Family Unit := fun n Φ => run tLong n Φ

/-- The hidden-length family `C_N`: after the first success it returns if and only if
`n = N`; abnormal answers keep their actual prefix. -/
def famC (N : Nat) : Family Unit := fun n Φ =>
  match Φ [] () with
  | .normal =>
    if n = N then retAt 1
    else
      match Φ [()] () with
      | .normal => retAt 2
      | r => stopAt r 1
  | r => stopAt r 0

theorem famG_realized : Realizes tLong famG := fun _ _ => rfl

theorem famC_off (N n : Nat) (h : n ≠ N) (Φ : Prov Unit) : famC N n Φ = famG n Φ := by
  simp only [famC, famG, run, go, tLong, h, if_false, List.nil_append, List.length_nil]
  cases Φ [] () <;> simp

theorem famC_at (N : Nat) : famC N N allNormal ≠ famG N allNormal := by
  simp [famC, famG, run, go, tLong, allNormal, retAt]

theorem delivered_only_excludes_CN (N : Nat) (c : Ctl Unit) :
    ¬ ∀ n, run c n allNormal = famC N n allNormal := by
  intro H
  have h1 := H N
  have h2 := H (N + 2)
  have hp : par (N + 2 + 1) = par (N + 1) := by
    rw [show N + 2 + 1 = (N + 1) + 2 by omega, par_add_two]
  simp only [run, go, famC, allNormal, if_true, show N + 2 ≠ N by omega, if_false,
    List.nil_append, List.length_nil, Nat.add_zero, hp] at h1 h2
  cases h0 : c [] with
  | none => rw [h0] at h1; simp [retAt] at h1
  | some u =>
    rw [h0] at h1 h2
    cases h3 : c [par (N + 1)] with
    | none => rw [h3] at h2; simp [retAt] at h2
    | some v => rw [h3] at h1; simp [retAt] at h1

theorem notRealizable_CN (N : Nat) : ¬ ∃ c, Realizes c (famC N) := by
  rintro ⟨c, hc⟩
  exact delivered_only_excludes_CN N c (fun n => hc n allNormal)

theorem exists_above (F : Finset Nat) : ∃ N, ∀ n ∈ F, n < N := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max N (a + 1), fun n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with h | h
    · omega
    · have := hN n h; omega

theorem d3_diagonal (F : Finset Nat) :
    ∃ N, N ∉ F ∧ (∀ n ∈ F, ∀ Φ, famC N n Φ = famG n Φ) ∧
      famC N N allNormal ≠ famG N allNormal ∧
      (∀ d, hist N d = hist (N + 2) d) ∧
      (famC N N allNormal).word ≠ (famC N (N + 2) allNormal).word := by
  obtain ⟨N, hN⟩ := exists_above F
  have hout : N ∉ F := fun h => Nat.lt_irrefl N (hN N h)
  refine ⟨N, hout, fun n hn Φ => famC_off N n (fun e => hout (by rw [← e]; exact hn)) Φ,
    famC_at _, fun d => (hist_add_two _ d).symm, ?_⟩
  simp only [famC, allNormal, if_true, show N + 2 ≠ N by omega, if_false, retAt]
  decide

theorem d3_no_finite_suite (F : Finset Nat) (accept : Family Unit → Prop)
    (hF : ∀ f f', (∀ n ∈ F, ∀ Φ, f n Φ = f' n Φ) → accept f → accept f') :
    ¬ ∀ f, accept f ↔ ∃ c, Realizes c f := by
  intro H
  obtain ⟨N, _, hagree, _⟩ := d3_diagonal F
  have hG : accept famG := (H famG).2 ⟨tLong, famG_realized⟩
  have hC : accept (famC N) := hF famG (famC N) (fun n hn Φ => (hagree n hn Φ).symm) hG
  exact notRealizable_CN N ((H _).1 hC)

/-- The lengths `0` to `B`. -/
def upto : Nat → Finset Nat
  | 0 => {0}
  | B + 1 => insert (B + 1) (upto B)

theorem mem_upto (B N : Nat) (h : N ≤ B) : N ∈ upto B := by
  induction B with
  | zero => rw [show N = 0 by omega]; exact Finset.mem_singleton_self 0
  | succ B ih =>
    unfold upto
    by_cases e : N = B + 1
    · rw [e]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih (by omega))

theorem d3_bounded_false (B : Nat) :
    ∃ F : Finset Nat, ∀ N ≤ B, ∃ n ∈ F, famC N n allNormal ≠ famG n allNormal :=
  ⟨upto B, fun N hN => ⟨N, mem_upto B N hN, famC_at N⟩⟩

/-! ## the two-state hidden initializer -/

/-- A Mealy controller: a root output per state and a step on the delivered parity. -/
structure Machine (σ α : Type) where
  out : σ → Option α
  step : σ → Bool → Option α × σ

/-- The decision table of a machine from the state `q`, at the bound 2. -/
def Machine.table {σ α : Type} (m : Machine σ α) (q : σ) : Ctl α
  | [] => m.out q
  | [p] => (m.step q p).1
  | _ => none

/-- The two states. -/
inductive St2
  | short
  | long
  deriving DecidableEq, Repr

/-- The fixed graph: request at the root; `short` returns; `long` requests and moves to
`short`. -/
def twoState : Machine St2 Unit where
  out _ := some ()
  step q _ := match q with
    | .short => (none, .short)
    | .long => (some (), .short)

/-- The hidden initializer: `short` if and only if `n = N`. -/
def initOf (N n : Nat) : St2 := if n = N then .short else .long

theorem hiddenInit_realizes_CN (N n : Nat) (Φ : Prov Unit) :
    run (twoState.table (initOf N n)) n Φ = famC N n Φ := by
  by_cases h : n = N
  · subst h
    simp only [run, go, famC, initOf, if_true, Machine.table, twoState, List.nil_append,
      List.length_nil]
    cases Φ [] () <;> rfl
  · rw [famC_off N n h]
    simp only [run, go, famG, tLong, initOf, h, if_false, Machine.table, twoState,
      List.nil_append, List.length_nil]

theorem fixedRoot_excludes_CN {σ : Type} (m : Machine σ Unit) (q : σ) (N : Nat) :
    ¬ ∀ n, run (m.table q) n allNormal = famC N n allNormal :=
  delivered_only_excludes_CN N (m.table q)

theorem twoState_fixedRoot_false (N : Nat) :
    ¬ ∃ q : St2, ∀ n Φ, run (twoState.table q) n Φ = famC N n Φ := by
  rintro ⟨q, hq⟩
  exact fixedRoot_excludes_CN twoState q N (fun n => hq n allNormal)

/-! ## D8: immediate memory on an isolated chain -/

/-- The evaluator for a controller on (stage, latest parity). -/
def goImm {α : Type} (c : Nat → Option Bool → Option α) (Φ : Prov α) (n : Nat) :
    Nat → List α → Option Bool → Answer
  | 0, args, _ => retAt args.length
  | k + 1, args, p =>
    match c args.length p with
    | none => retAt args.length
    | some x =>
      match Φ args x with
      | .normal => goImm c Φ n k (args ++ [x]) (some (par (n + args.length + 1)))
      | r => stopAt r args.length

/-- The reconstruction `p_r = p_d xor par (d - r)` for `1 ≤ r ≤ d`. -/
def recon (d : Nat) (p : Bool) : List Bool :=
  (List.range d).map (fun i => xor p (par (d - (i + 1))))

/-- The immediate controller of a history table; stage 0 uses the root-only entry. -/
def immOf {α : Type} (c : Ctl α) : Nat → Option Bool → Option α
  | _, none => c []
  | d, some p => c (recon d p)

/-- The latest delivered parity after `d` successes. -/
def latest (n : Nat) : Nat → Option Bool
  | 0 => none
  | d + 1 => some (par (n + d + 1))

theorem recon_hist (n d : Nat) : recon d (par (n + d)) = hist n d := by
  unfold recon hist
  refine List.map_congr_left (fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [show n + d = (n + i + 1) + (d - (i + 1)) by omega, par_add]
  cases par (n + i + 1) <;> cases par (d - (i + 1)) <;> rfl

private theorem imm_at {α : Type} (c : Ctl α) (n d : Nat) :
    immOf c d (latest n d) = c (hist n d) := by
  cases d with
  | zero => rfl
  | succ d =>
    simp only [immOf, latest]
    rw [← recon_hist n (d + 1), show n + (d + 1) = n + d + 1 by omega]

private theorem hist_succ (n d : Nat) : hist n (d + 1) = hist n d ++ [par (n + d + 1)] := by
  simp [hist, List.range_succ]

private theorem go_imm {α : Type} (c : Ctl α) (Φ : Prov α) (n : Nat) :
    ∀ k (args : List α),
      goImm (immOf c) Φ n k args (latest n args.length) = go c Φ n k args (hist n args.length)
  | 0, _ => rfl
  | k + 1, args => by
    simp only [goImm, go, imm_at]
    cases c (hist n args.length) with
    | none => rfl
    | some x =>
      simp only
      cases Φ args x with
      | normal =>
        have h := go_imm c Φ n k (args ++ [x])
        simp only [List.length_append, List.length_singleton, latest, hist_succ] at h
        exact h
      | _ => rfl

theorem d8_immediate_memory {α : Type} (c : Ctl α) (Φ : Prov α) (n K : Nat) :
    goImm (immOf c) Φ n K [] none = go c Φ n K [] [] :=
  go_imm c Φ n K []

/-- At bound 3: two fixed requests, then the first delivered parity. -/
def earlier : Ctl Bool
  | [] => some false
  | [_] => some false
  | [p, _] => some p
  | _ => none

/-- At bound 3: two fixed requests, then the negated latest parity. -/
def immediateOpp : Ctl Bool
  | [] => some false
  | [_] => some false
  | [_, q] => some (!q)
  | _ => none

/-- The mutant: the latest parity without the negation. -/
def latestMutant : Ctl Bool
  | [] => some false
  | [_] => some false
  | [_, q] => some q
  | _ => none

theorem earlier_parity_positive_control (n : Nat) (Φ : Prov Bool) :
    go earlier Φ n 3 [] [] = go immediateOpp Φ n 3 [] [] := by
  have hp : (!par (n + 1 + 1)) = par (n + 0 + 1) := by
    rw [show n + 1 + 1 = (n + 0 + 1) + 1 by omega, par_succ]; cases par (n + 0 + 1) <;> rfl
  simp only [go, earlier, immediateOpp, List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append]
  rw [hp]

/-- A provider that refuses the third request on the argument `true` only. -/
def thirdTrue : Prov Bool := fun args x =>
  if args.length = 2 ∧ x = true then .survivor else .normal

theorem latest_mutant_separated :
    go earlier thirdTrue 0 3 [] [] ≠ go latestMutant thirdTrue 0 3 [] [] := by
  decide

end Minerva.Affect.TrajectoryRenewal

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.TrajectoryRenewal.go' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.go

/-- info: 'Minerva.Affect.TrajectoryRenewal.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.run

/-- info: 'Minerva.Affect.TrajectoryRenewal.famC' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.famC

/-- info: 'Minerva.Affect.TrajectoryRenewal.goImm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.goImm

/-- info: 'Minerva.Affect.TrajectoryRenewal.recon' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.recon

/-- info: 'Minerva.Affect.TrajectoryRenewal.par_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.par_succ

/-- info: 'Minerva.Affect.TrajectoryRenewal.par_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.par_add

/-- info: 'Minerva.Affect.TrajectoryRenewal.par_add_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.par_add_two

/-- info: 'Minerva.Affect.TrajectoryRenewal.hist_add_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.hist_add_two

/-- info: 'Minerva.Affect.TrajectoryRenewal.d1_no_later_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d1_no_later_stop

/-- info: 'Minerva.Affect.TrajectoryRenewal.d1_markers_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d1_markers_agree

/-- info: 'Minerva.Affect.TrajectoryRenewal.d1_marker_basis_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d1_marker_basis_fails

/-- info: 'Minerva.Affect.TrajectoryRenewal.d2_no_coded_frontier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d2_no_coded_frontier

/-- info: 'Minerva.Affect.TrajectoryRenewal.d2_choice_invisible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d2_choice_invisible

/-- info: 'Minerva.Affect.TrajectoryRenewal.d2_needs_legality' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d2_needs_legality

/-- info: 'Minerva.Affect.TrajectoryRenewal.famG_realized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.famG_realized

/-- info: 'Minerva.Affect.TrajectoryRenewal.famC_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.famC_off

/-- info: 'Minerva.Affect.TrajectoryRenewal.famC_at' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.famC_at

/-- info: 'Minerva.Affect.TrajectoryRenewal.delivered_only_excludes_CN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.delivered_only_excludes_CN

/-- info: 'Minerva.Affect.TrajectoryRenewal.notRealizable_CN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.notRealizable_CN

/-- info: 'Minerva.Affect.TrajectoryRenewal.exists_above' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.exists_above

/-- info: 'Minerva.Affect.TrajectoryRenewal.d3_diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d3_diagonal

/-- info: 'Minerva.Affect.TrajectoryRenewal.d3_no_finite_suite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d3_no_finite_suite

/-- info: 'Minerva.Affect.TrajectoryRenewal.mem_upto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.mem_upto

/-- info: 'Minerva.Affect.TrajectoryRenewal.d3_bounded_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d3_bounded_false

/-- info: 'Minerva.Affect.TrajectoryRenewal.hiddenInit_realizes_CN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.hiddenInit_realizes_CN

/-- info: 'Minerva.Affect.TrajectoryRenewal.fixedRoot_excludes_CN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.fixedRoot_excludes_CN

/-- info: 'Minerva.Affect.TrajectoryRenewal.twoState_fixedRoot_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.twoState_fixedRoot_false

/-- info: 'Minerva.Affect.TrajectoryRenewal.recon_hist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.recon_hist

/-- info: 'Minerva.Affect.TrajectoryRenewal.d8_immediate_memory' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.d8_immediate_memory

/-- info: 'Minerva.Affect.TrajectoryRenewal.earlier_parity_positive_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.earlier_parity_positive_control

/-- info: 'Minerva.Affect.TrajectoryRenewal.latest_mutant_separated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewal.latest_mutant_separated
