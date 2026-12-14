import Minerva.Affect.TrajectoryRenewal

/-!
# Finite candidate-class membership for one renewed owner at the store

This module states Theorem C (report lines 380-389) for one owner at the append bound
K = 2 with the hidden length `n` in {0..3}. It uses the store semantics intake
("Stops are controller operations", "Production facts"). The suite is a sufficient sub-suite
of the legal experiments (a basis, by `normal_iff_all`) over whole legal providers; the
witness family of Theorem B (report lines 346-369) has 164 members at K = 2.

* The store model. At each request the controller selects an `Op` (`append a`,
  `refuseAfterAppend a`, `faultAfterAppend a`) or returns. The provider gives a `Resp`: accept,
  or the allowance refusal. The allowance refusal refuses every operation alike, writes nothing
  and returns the owner. After an accepted entry `go` applies the epoch guard at `epochCursor`;
  the allowance guard is first. An accepted `append a` writes `a`, delivers `par (n + |w| + 1)`
  and continues. `refuseAfterAppend a` writes `a`, returns the renewed owner and stops.
  `faultAfterAppend a` writes `a`, returns no owner and stops. Each entry advances the lease,
  a refusal also. `Answer`: tag, word of written bits, lease, returned owner generation. A stop
  ends the chain, so no decision reads a stop tag; the controller reads the parity history.
* `LegalProv`: the response reads the stage only (the allowance counter), not the word and not
  the operation (the D2 shape). `Suite`: the all-normal slots at `n = 0` to `3` and the
  allowance refusal at the first request (`suite_legal`).
* `Src` (`adm_count`, 103; `adm_nodup`): delivered-only tables (`adm_delivered_only`).
  `Raw` (`cand_count`, 7224; `cand_nodup`): the represented language. It has the source
  shapes, the follow-up readers `app a g₀ g₁ g₂ g₃` that select `g_n`, the root readers
  `root r₀ r₁ r₂ r₃` that select `r_n`, and `init N a b`, the two-state graph of R1 with the
  hidden initializer `initOf N`. `Src.toRaw` is the embedding (`adm_sub`).
* Counts. Seven actions: return, or one of three operations with one of two arguments.
  Sources: `1 + 2 + 2 + 2 * 7^2 = 103` (return, a committing stop, or an append and one action
  per delivered parity). Candidates: `5 + 2 * 7^4 + 7^4 + 4 * 2 * 2 = 7224`. Accepted:
  `5 + 2 * 7^2 + 7 = 110`, the follow-up readers with `g₀ = g₂` and `g₁ = g₃` and the seven
  constant root readers; the seven duplicate source behaviours, so 103 behaviours are accepted.
* `run_eq_of_decR`, `decR_of_normal`, `echo_recovers_schedule_cand`: the decisions on the
  all-normal path give the run on every provider, and the all-normal answer gives the
  decisions (`decode`). The word is the argument sequence (the echo, Q171).
* `membership_iff` (Theorem C): the suite accepts a candidate if and only if one admitted source
  agrees with it on every legal provider at every `n`. `member_iff_every_provider`: the
  agreement holds on every provider, legal or not: the all-normal slots determine every legal
  run, because the argument echo recovers the decisions and `epoch_silent` makes the epoch
  refusal silent.
  `member_iff_toSrc`, `accepted_count`: 110 of the 7224 candidates pass.
* Pins. `hidden_reader_rejected`: the `famC N` shape fails for each `N`, with equal views at `N`
  and `N + 2` and different words (`peek_word_lengths` gives the word lengths of R1's `famC`).
  `initializer_rejected`, `init_realizes_peek`, `init_from_twoState`: the hidden initializer has
  the family of the `famC N` shape and fails. `parity_root_rejected`: a root reader of the parity
  of `n` fails, though its decisions at `n` and `n + 2` are equal. `stop_slot_inert`: without the
  stop slot the accepted set is the same. `normal_slots_needed`: without the normal slot at any
  one `k` a hidden reader passes. `committing_stop_in_word`: a committing stop keeps its factor;
  a refusal returns the owner and a fault returns none. `lease_counts_entries`: a refusal and a
  success advance the lease alike and differ in the word. `allowance_before_epoch`: at the
  cursor the allowance refusal comes first. `epoch_silent`: the epoch refusal never fires here.
* Weakened statements. `membership_zero_false`: with the slots at `n = 0` only the iff is false.
  The echo statement for `Raw` is true (`echo_recovers_schedule_cand`): at each `n` a candidate
  is one table. A hidden reader changes its schedule across `n`, and its words show it.

Non-claims. The fixture is finite and store-faithful at K = 2 with `n ≤ 3`. The epoch refusal
and the lease exhaustion refusal are parameters that never fire here; lease exhaustion is not
modelled. The refusal packet's echo is not in `Answer`. There is no claim about the actual runs
of the production store, no Theorem A (W-method), no Theorem D link to RP1 to RP5, no
composition and no Rust.
-/

namespace Minerva.Affect.TrajectoryRenewalMembership

open Minerva.Affect.TrajectoryRenewal (par Ctl Machine St2 initOf twoState hist famC)

/-! ## Operations, provider responses and answers -/

/-- The operations that the controller selects at one request. -/
inductive Op
  | append (a : Bool)
  | refuseAfterAppend (a : Bool)
  | faultAfterAppend (a : Bool)
  deriving DecidableEq, Repr

/-- The argument of an operation. -/
def Op.arg : Op → Bool
  | .append a => a
  | .refuseAfterAppend a => a
  | .faultAfterAppend a => a

/-- The provider response at one entry: accept, or the allowance refusal. -/
inductive Resp
  | accept
  | refuse
  deriving DecidableEq, Repr

/-- Completed-answer tags. -/
inductive Tag
  | ret
  | refused
  | fault
  | allowance
  | epoch
  deriving DecidableEq, Repr

/-- A completed answer: tag, word of appended bits, lease, returned owner generation. -/
structure Answer where
  tag : Tag
  word : List Bool
  lease : Nat
  owner : Option Nat
  deriving DecidableEq, Repr

/-- A deterministic provider: a response for each committed word and next operation. -/
abbrev Prov := List Bool → Op → Resp

/-- Legal at the store: the response reads the stage only, not the word and not the
operation. -/
def LegalProv (Φ : Prov) : Prop :=
  ∀ w w' o o', w.length = w'.length → Φ w o = Φ w' o'

/-- The all-normal provider. -/
def allNormal : Prov := fun _ _ => .accept

/-- The allowance refusal at the first request. -/
def refuseFirst : Prov
  | [], _ => .refuse
  | _ :: _, _ => .accept

/-- The lease at the start of a run. -/
def leaseStart : Nat := 100

/-- The exceptional cursor of the epoch refusal. -/
def epochCursor : Nat := 18446744073709551615

/-- Canonical return with the committed word `w` at lease `g`. -/
def retAt (w : List Bool) (g : Nat) : Answer := ⟨.ret, w, g, some w.length⟩

/-- The store evaluator with epoch cursor `E`, fuel, committed word `w`, delivered history `h`
and lease `g`. -/
def go (E : Nat) (t : Ctl Op) (Φ : Prov) (n : Nat) :
    Nat → List Bool → List Bool → Nat → Answer
  | 0, w, _, g => retAt w g
  | k + 1, w, h, g =>
    match t h with
    | none => retAt w g
    | some o =>
      match Φ w o with
      | .refuse => ⟨.allowance, w, g + 1, some w.length⟩
      | .accept =>
        if n + w.length = E then ⟨.epoch, w, g + 1, some w.length⟩
        else
          match o with
          | .append a => go E t Φ n k (w ++ [a]) (h ++ [par (n + w.length + 1)]) (g + 1)
          | .refuseAfterAppend a => ⟨.refused, w ++ [a], g + 1, some (w.length + 1)⟩
          | .faultAfterAppend a => ⟨.fault, w ++ [a], g + 1, none⟩

/-! ## Decisions -/

/-- A table of depth two: the root action and a follow-up on the first delivered parity. -/
def table2 (r : Option Op) (k : Bool → Option Op) : Ctl Op
  | [] => r
  | [p] => k p
  | _ :: _ :: _ => none

/-- The decisions on the all-normal path at `n`: the root action and, after a root append, the
follow-up at the delivered parity `par (n + 1)`. -/
def dec (t : Ctl Op) (n : Nat) : Option Op × Option Op :=
  match t [] with
  | some (.append a) => (some (.append a), t [par (n + 1)])
  | r => (r, none)

/-- The depth-two table of the decisions. -/
def norm (t : Ctl Op) (n : Nat) : Ctl Op := table2 (dec t n).1 (fun _ => (dec t n).2)

/-- The decisions read back from an all-normal answer. -/
def decode (x : Answer) : Option Op × Option Op :=
  match x.tag, x.word with
  | .ret, [a] => (some (.append a), none)
  | .refused, [a] => (some (.refuseAfterAppend a), none)
  | .fault, [a] => (some (.faultAfterAppend a), none)
  | .ret, [a, b] => (some (.append a), some (.append b))
  | .refused, [a, b] => (some (.append a), some (.refuseAfterAppend b))
  | .fault, [a, b] => (some (.append a), some (.faultAfterAppend b))
  | _, _ => (none, none)

/-- The requests of a decision pair, in order. -/
def reqs (d : Option Op × Option Op) : List Op := d.1.toList ++ d.2.toList

private theorem go_norm (E : Nat) (t : Ctl Op) (Φ : Prov) (n g : Nat) :
    go E t Φ n 2 [] [] g = go E (norm t n) Φ n 2 [] [] g := by
  unfold norm dec
  rcases h0 : t [] with _ | (a | a | a) <;> simp [go, table2, h0]

private theorem decode_go (E : Nat) (t : Ctl Op) (n g : Nat) (h₀ : n ≠ E) (h₁ : n + 1 ≠ E) :
    decode (go E t allNormal n 2 [] [] g) = dec t n ∧
      (go E t allNormal n 2 [] [] g).word = (reqs (dec t n)).map Op.arg := by
  rw [go_norm]
  unfold norm dec
  rcases h0 : t [] with _ | (a | a | a)
  · simp [go, table2, decode, reqs, retAt]
  · rcases h1 : t [par (n + 1)] with _ | (b | b | b) <;>
      simp [go, table2, allNormal, decode, reqs, h₀, h₁, Op.arg, retAt]
  · simp [go, table2, allNormal, decode, reqs, h₀, Op.arg]
  · simp [go, table2, allNormal, decode, reqs, h₀, Op.arg]

/-! ## Candidates and admitted sources -/

/-- An admitted source: a delivered-only table. `app a onF onT` appends `a` and then follows
`onF` or `onT` at the delivered parity. -/
inductive Src
  | ret
  | refuse (a : Bool)
  | fault (a : Bool)
  | app (a : Bool) (onF onT : Option Op)
  deriving DecidableEq, Repr

/-- The table of a source. It reads the delivered parity history only. -/
def Src.table : Src → Ctl Op
  | .ret => table2 none (fun _ => none)
  | .refuse a => table2 (some (.refuseAfterAppend a)) (fun _ => none)
  | .fault a => table2 (some (.faultAfterAppend a)) (fun _ => none)
  | .app a onF onT => table2 (some (.append a)) (fun p => if p then onT else onF)

/-- A raw candidate. `app a g₀ g₁ g₂ g₃` appends `a` and then follows `g_n`; `root r₀ r₁ r₂ r₃`
does `r_n` at the root and then returns; `init N a b` is the two-state graph with the hidden
initializer `initOf N`. -/
inductive Raw
  | ret
  | refuse (a : Bool)
  | fault (a : Bool)
  | app (a : Bool) (g₀ g₁ g₂ g₃ : Option Op)
  | root (r₀ r₁ r₂ r₃ : Option Op)
  | init (N : Fin 4) (a b : Bool)
  deriving DecidableEq, Repr

/-- The entry of a four-entry table at `n`. -/
def pick4 {β : Type} (n : Fin 4) (x₀ x₁ x₂ x₃ : β) : β :=
  match n with
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | _ => x₃

/-- The two-state graph of R1 with arguments: append `a` at the root; `short` returns; `long`
appends `b` and moves to `short`. -/
def initMachine (a b : Bool) : Machine St2 Op where
  out _ := some (.append a)
  step q _ := match q with
    | .short => (none, .short)
    | .long => (some (.append b), .short)

/-- The table of a candidate at the hidden length `n`. -/
def Raw.tableAt : Raw → Fin 4 → Ctl Op
  | .ret, _ => table2 none (fun _ => none)
  | .refuse a, _ => table2 (some (.refuseAfterAppend a)) (fun _ => none)
  | .fault a, _ => table2 (some (.faultAfterAppend a)) (fun _ => none)
  | .app a g₀ g₁ g₂ g₃, n => table2 (some (.append a)) (fun _ => pick4 n g₀ g₁ g₂ g₃)
  | .root r₀ r₁ r₂ r₃, n => table2 (pick4 n r₀ r₁ r₂ r₃) (fun _ => none)
  | .init N a b, n => (initMachine a b).table (initOf N.val n.val)

/-- The embedding: `par (n + 1)` is `true` at `n = 0, 2` and `false` at `n = 1, 3`. -/
def Src.toRaw : Src → Raw
  | .ret => .ret
  | .refuse a => .refuse a
  | .fault a => .fault a
  | .app a onF onT => .app a onT onF onT onF

/-- The source of a root action with a return follow-up. -/
def Src.ofRoot : Option Op → Src
  | none => .ret
  | some (.append a) => .app a none none
  | some (.refuseAfterAppend a) => .refuse a
  | some (.faultAfterAppend a) => .fault a

/-- The syntactic decoder of a coherent candidate. -/
def Raw.toSrc? : Raw → Option Src
  | .ret => some .ret
  | .refuse a => some (.refuse a)
  | .fault a => some (.fault a)
  | .app a g₀ g₁ g₂ g₃ => if g₀ = g₂ ∧ g₁ = g₃ then some (.app a g₁ g₀) else none
  | .root r₀ r₁ r₂ r₃ => if r₁ = r₀ ∧ r₂ = r₀ ∧ r₃ = r₀ then some (Src.ofRoot r₀) else none
  | .init _ _ _ => none

/-- The run of a candidate at the hidden length `n` with the append bound 2. -/
def run (c : Raw) (n : Fin 4) (Φ : Prov) : Answer :=
  go epochCursor (c.tableAt n) Φ n.val 2 [] [] leaseStart

/-- The decisions of a candidate at `n`. -/
def decR (c : Raw) (n : Fin 4) : Option Op × Option Op := dec (c.tableAt n) n.val

/-- The seven actions. -/
def acts : List (Option Op) :=
  [none, some (.append false), some (.append true), some (.refuseAfterAppend false),
    some (.refuseAfterAppend true), some (.faultAfterAppend false), some (.faultAfterAppend true)]

/-- The two arguments. -/
def bools : List Bool := [false, true]

/-- The four hidden lengths. -/
def fins : List (Fin 4) := [0, 1, 2, 3]

/-- The admitted class. -/
def Adm : List Src :=
  .ret :: (bools.map .refuse ++ bools.map .fault ++
    bools.flatMap fun a => acts.flatMap fun f => acts.map fun t => .app a f t)

/-- The represented candidate language. -/
def Cand : List Raw :=
  .ret :: (bools.map .refuse ++ bools.map .fault ++
    (bools.flatMap fun a => acts.flatMap fun g₀ => acts.flatMap fun g₁ =>
      acts.flatMap fun g₂ => acts.map fun g₃ => .app a g₀ g₁ g₂ g₃) ++
    (acts.flatMap fun r₀ => acts.flatMap fun r₁ => acts.flatMap fun r₂ =>
      acts.map fun r₃ => .root r₀ r₁ r₂ r₃) ++
    (fins.flatMap fun N => bools.flatMap fun a => bools.map fun b => .init N a b))

/-- The index of an action in `acts`. -/
def actCode : Option Op → Nat
  | none => 0
  | some (.append a) => 1 + a.toNat
  | some (.refuseAfterAppend a) => 3 + a.toNat
  | some (.faultAfterAppend a) => 5 + a.toNat

/-- The index of a candidate in `Cand`. -/
def Raw.code : Raw → Nat
  | .ret => 0
  | .refuse a => 1 + a.toNat
  | .fault a => 3 + a.toNat
  | .app a g₀ g₁ g₂ g₃ =>
    5 + a.toNat * 2401 + actCode g₀ * 343 + actCode g₁ * 49 + actCode g₂ * 7 + actCode g₃
  | .root r₀ r₁ r₂ r₃ =>
    4807 + actCode r₀ * 343 + actCode r₁ * 49 + actCode r₂ * 7 + actCode r₃
  | .init N a b => 7208 + N.val * 4 + a.toNat * 2 + b.toNat

private theorem mem_fins (n : Fin 4) : n ∈ fins := by
  rcases n with ⟨_ | _ | _ | _ | k, hk⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  · exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 4 k))

private theorem mem_acts (x : Option Op) : x ∈ acts := by
  rcases x with _ | (a | a | a)
  · decide
  all_goals cases a <;> decide

private theorem mem_bools (a : Bool) : a ∈ bools := by
  cases a <;> decide

theorem mem_Adm (s : Src) : s ∈ Adm := by
  cases s with
  | ret => exact List.mem_cons_self
  | refuse a => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (mem_bools a))))
  | fault a => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (mem_bools a))))
  | app a f t => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨a, mem_bools a, List.mem_flatMap.2 ⟨f, mem_acts f, List.mem_map_of_mem (mem_acts t)⟩⟩))

theorem mem_Cand (c : Raw) : c ∈ Cand := by
  cases c with
  | ret => exact List.mem_cons_self
  | refuse a => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_bools a))))))
  | fault a => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (mem_bools a))))))
  | app a g₀ g₁ g₂ g₃ => exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨a, mem_bools a,
        List.mem_flatMap.2 ⟨g₀, mem_acts g₀, List.mem_flatMap.2 ⟨g₁, mem_acts g₁,
          List.mem_flatMap.2 ⟨g₂, mem_acts g₂, List.mem_map_of_mem (mem_acts g₃)⟩⟩⟩⟩))))
  | root r₀ r₁ r₂ r₃ => exact List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨r₀, mem_acts r₀, List.mem_flatMap.2
        ⟨r₁, mem_acts r₁, List.mem_flatMap.2 ⟨r₂, mem_acts r₂,
          List.mem_map_of_mem (mem_acts r₃)⟩⟩⟩)))
  | init N a b => exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨N, mem_fins N, List.mem_flatMap.2 ⟨a, mem_bools a, List.mem_map_of_mem (mem_bools b)⟩⟩))

theorem adm_count : Adm.length = 103 := by decide +kernel

theorem cand_count : Cand.length = 7224 := by decide +kernel

theorem adm_nodup : Adm.Nodup := by decide +kernel

/-- A strictly ascending list. -/
def ascending : List Nat → Bool
  | a :: b :: l => decide (a < b) && ascending (b :: l)
  | _ => true

private theorem ascending_lt : ∀ (a : Nat) (l : List Nat), ascending (a :: l) = true →
    ∀ x ∈ l, a < x
  | _, [], _, _, hx => nomatch hx
  | a, b :: l, h, x, hx => by
    have h' := Bool.and_eq_true_iff.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact of_decide_eq_true h'.1
    · exact Nat.lt_trans (of_decide_eq_true h'.1) (ascending_lt b l h'.2 x hx)

private theorem ascending_pairwise : ∀ l : List Nat, ascending l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [a], h => .cons (ascending_lt a [] h) .nil
  | a :: b :: l, h =>
    .cons (ascending_lt a (b :: l) h) (ascending_pairwise (b :: l) (Bool.and_eq_true_iff.1 h).2)

theorem cand_code : ascending (Cand.map Raw.code) = true ∧ (Cand.map Raw.code).head? = some 0 ∧
    (Cand.map Raw.code).getLast? = some 7223 := by decide +kernel

theorem cand_nodup : Cand.Nodup :=
  (ascending_pairwise _ cand_code.1).of_map Raw.code fun _ _ h e => by
    subst e; exact Nat.lt_irrefl _ h

theorem adm_sub : ∀ s ∈ Adm, s.toRaw ∈ Cand := fun s _ => mem_Cand s.toRaw

/-! ## Legality, the suite and the epoch cursor -/

theorem epoch_silent : ∀ n : Fin 4, ∀ d ≤ 1, n.val + d ≠ epochCursor := by
  intro n d hd
  have := n.isLt
  unfold epochCursor
  omega

private theorem allNormal_legal : LegalProv allNormal := fun _ _ _ _ _ => rfl

private theorem refuseFirst_legal : LegalProv refuseFirst := by
  intro w w' o o' h
  cases w <;> cases w'
  · rfl
  · cases h
  · cases h
  · rfl

/-- A test slot: a start length and a whole provider. -/
structure Slot where
  start : Fin 4
  prov : Prov

/-- The all-normal slot at the start `n`. -/
def normalSlot (n : Fin 4) : Slot := ⟨n, allNormal⟩

/-- The allowance-refusal slot at the first request. -/
def stopSlot : Slot := ⟨0, refuseFirst⟩

/-- A sufficient sub-suite of the legal experiments (a basis, by `normal_iff_all`): four normal
slots and one stop slot. Theorem B's witness family has 164 members at K = 2. -/
def Suite : List Slot := fins.map normalSlot ++ [stopSlot]

/-- The suite without the stop slot. -/
def normalSuite : List Slot := fins.map normalSlot

/-- The suite without the normal slot at `k`. -/
def dropNormal (k : Fin 4) : List Slot := (fins.filter (· ≠ k)).map normalSlot ++ [stopSlot]

/-- The slots at `n = 0` only. -/
def zeroSuite : List Slot := [normalSlot 0, stopSlot]

theorem suite_legal : ∀ σ ∈ Suite, LegalProv σ.prov := by
  intro σ h
  simp only [Suite, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with ⟨n, _, rfl⟩ | rfl
  · exact allNormal_legal
  · exact refuseFirst_legal

/-- Theorem C over the suite `S`: one admitted source agrees with `c` on every slot. -/
def memberOn (S : List Slot) (c : Raw) : Prop :=
  ∃ a ∈ Adm, ∀ σ ∈ S, run c σ.start σ.prov = run a.toRaw σ.start σ.prov

instance (S : List Slot) : DecidablePred (memberOn S) := fun c => by
  unfold memberOn; infer_instance

/-- Acceptance by the suite. -/
def member (c : Raw) : Prop := memberOn Suite c

instance : DecidablePred member := fun c => by unfold member; infer_instance

/-- Extensional membership: one admitted source agrees with `c` on every legal provider. -/
def LegalEq (c : Raw) : Prop :=
  ∃ a ∈ Adm, ∀ (n : Fin 4) (Φ : Prov), LegalProv Φ → run c n Φ = run a.toRaw n Φ

/-! ## Decisions determine runs; normal answers determine decisions -/

theorem run_eq_of_decR {c c' : Raw} {n : Fin 4} (h : decR c n = decR c' n) (Φ : Prov) :
    run c n Φ = run c' n Φ := by
  unfold run
  rw [go_norm, go_norm (t := c'.tableAt n)]
  unfold norm
  unfold decR at h
  rw [h]

private theorem silent (n : Fin 4) : n.val ≠ epochCursor ∧ n.val + 1 ≠ epochCursor :=
  ⟨by simpa using epoch_silent n 0 (Nat.zero_le 1), epoch_silent n 1 (Nat.le_refl 1)⟩

theorem echo_recovers_schedule_cand (c : Raw) (n : Fin 4) :
    decode (run c n allNormal) = decR c n ∧
      (run c n allNormal).word = (reqs (decR c n)).map Op.arg :=
  decode_go _ _ _ _ (silent n).1 (silent n).2

theorem decR_of_normal {c c' : Raw} {n : Fin 4} (h : run c n allNormal = run c' n allNormal) :
    decR c n = decR c' n := by
  rw [← (echo_recovers_schedule_cand c n).1, ← (echo_recovers_schedule_cand c' n).1, h]

theorem normal_iff_all (c c' : Raw) :
    (∀ n, run c n allNormal = run c' n allNormal) ↔ ∀ n Φ, run c n Φ = run c' n Φ :=
  ⟨fun h n Φ => run_eq_of_decR (decR_of_normal (h n)) Φ, fun h n => h n allNormal⟩

theorem memberOn_iff (S : List Slot) (hS : ∀ n, normalSlot n ∈ S) (c : Raw) :
    memberOn S c ↔ ∃ a ∈ Adm, ∀ n Φ, run c n Φ = run a.toRaw n Φ := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (normal_iff_all c a.toRaw).1 fun n => h _ (hS n)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun σ _ => h _ _⟩

private theorem suite_normal (n : Fin 4) : normalSlot n ∈ Suite :=
  List.mem_append_left _ (List.mem_map_of_mem (mem_fins n))

private theorem normalSuite_normal (n : Fin 4) : normalSlot n ∈ normalSuite :=
  List.mem_map_of_mem (mem_fins n)

theorem member_iff_every_provider (c : Raw) :
    member c ↔ ∃ a ∈ Adm, ∀ n Φ, run c n Φ = run a.toRaw n Φ :=
  memberOn_iff Suite suite_normal c

theorem legalEq_iff (c : Raw) : LegalEq c ↔ ∃ a ∈ Adm, ∀ n Φ, run c n Φ = run a.toRaw n Φ := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, (normal_iff_all c a.toRaw).1 fun n => h n allNormal allNormal_legal⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, fun n Φ _ => h n Φ⟩

/-- Theorem C: the suite accepts a candidate if and only if one admitted source agrees with it on
every legal provider. The premise `c ∈ Cand` is unused. -/
theorem membership_iff : ∀ c ∈ Cand, member c ↔
    ∃ a ∈ Adm, ∀ n Φ, LegalProv Φ → run c n Φ = run a.toRaw n Φ := fun c _ =>
  (member_iff_every_provider c).trans (legalEq_iff c).symm

theorem stop_slot_inert (c : Raw) : member c ↔ memberOn normalSuite c :=
  (member_iff_every_provider c).trans (memberOn_iff normalSuite normalSuite_normal c).symm

/-! ## The decided count -/

/-- Coherence: the root decision is the same at every `n`, and the decisions at `n` and
`n + 2` (equal delivered views) are equal. -/
def Coherent (c : Raw) : Prop :=
  ∀ n : Fin 4, (decR c n).1 = (decR c 0).1 ∧ decR c n = decR c (n + 2)

instance : DecidablePred Coherent := fun c => by unfold Coherent; infer_instance

theorem src_coherent : ∀ s ∈ Adm, Coherent s.toRaw := by decide +kernel

theorem coherent_iff_toSrc : ∀ c ∈ Cand, Coherent c ↔ (c.toSrc?).isSome := by decide +kernel

theorem toSrc_sound : ∀ c ∈ Cand, ∀ n : Fin 4, ∀ s ∈ (c.toSrc?).toList,
    decR c n = decR s.toRaw n := by decide +kernel

theorem adm_delivered_only : ∀ s ∈ Adm, ∀ n : Fin 4,
    dec (s.toRaw.tableAt n) n.val = dec s.table n.val := by decide +kernel

theorem member_iff_toSrc : ∀ c ∈ Cand, member c ↔ (c.toSrc?).isSome := by
  intro c hc
  rw [member_iff_every_provider]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [← coherent_iff_toSrc c hc]
    have hd : ∀ n, decR c n = decR a.toRaw n := fun n => decR_of_normal (h n allNormal)
    intro n
    rw [hd n, hd 0, hd (n + 2)]
    exact src_coherent a ha n
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s, mem_Adm s, fun n Φ =>
      run_eq_of_decR (toSrc_sound c hc n s (by simp [hs])) Φ⟩

theorem accepted_count : (Cand.filter fun c => decide (member c)).length = 110 := by
  have h : Cand.filter (fun c => decide (member c)) = Cand.filter fun c => (c.toSrc?).isSome :=
    List.filter_congr fun c hc => by simp [member_iff_toSrc c hc]
  rw [h]
  decide +kernel

/-! ## Pins -/

/-- The `famC N` shape: append `false`; after the first success return if and only if `n = N`,
else append `false`. -/
def peek (N : Fin 4) : Raw :=
  let g := fun k : Fin 4 => if k = N then none else some (Op.append false)
  .app false (g 0) (g 1) (g 2) (g 3)

theorem hidden_reader_rejected : ∀ N : Fin 4, peek N ∈ Cand ∧ ¬ member (peek N) ∧
    hist N.val 1 = hist (N + 2).val 1 ∧
    (run (peek N) N allNormal).word ≠ (run (peek N) (N + 2) allNormal).word := by
  intro N
  have h : (peek N).toSrc? = none ∧ hist N.val 1 = hist (N + 2).val 1 ∧
      (run (peek N) N allNormal).word ≠ (run (peek N) (N + 2) allNormal).word := by
    revert N; decide +kernel
  refine ⟨mem_Cand _, fun hm => ?_, h.2⟩
  have := (member_iff_toSrc _ (mem_Cand _)).1 hm
  rw [h.1] at this
  exact Bool.false_ne_true this

theorem peek_word_lengths : ∀ N n : Fin 4, (run (peek N) n allNormal).word.length =
    (famC N.val n.val Minerva.Affect.TrajectoryRenewal.allNormal).word.length := by
  decide +kernel

theorem init_realizes_peek (N n : Fin 4) (Φ : Prov) :
    run (.init N false false) n Φ = run (peek N) n Φ :=
  run_eq_of_decR (by revert N n; decide +kernel) Φ

theorem init_from_twoState (a : Bool) (q : St2) (h : List Bool) :
    (initMachine a a).table q h = (twoState.table q h).map (fun _ => Op.append a) := by
  rcases h with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> cases q <;> rfl

theorem initializer_rejected (N : Fin 4) (a b : Bool) : ¬ member (.init N a b) := by
  rw [member_iff_toSrc _ (mem_Cand _)]
  simp [Raw.toSrc?]

/-- A root reader of the parity of `n`. -/
def parityRoot : Raw :=
  .root (some (.append false)) (some (.append true)) (some (.append false)) (some (.append true))

theorem parity_root_rejected : ¬ member parityRoot ∧
    ∀ n : Fin 4, decR parityRoot n = decR parityRoot (n + 2) := by
  refine ⟨?_, by decide +kernel⟩
  rw [member_iff_toSrc _ (mem_Cand _)]
  decide

/-- The hidden reader that appends `false`, then appends `false` again at `n = k` only. -/
def spike (k : Fin 4) : Raw :=
  let g := fun j : Fin 4 => if j = k then some (Op.append false) else none
  .app false (g 0) (g 1) (g 2) (g 3)

private theorem spike_not_legalEq (k : Fin 4) : ¬ LegalEq (spike k) := by
  intro h
  have := (member_iff_toSrc _ (mem_Cand _)).1
    (((member_iff_every_provider _).trans (legalEq_iff _).symm).2 h)
  revert this; clear h; revert k; decide +kernel

theorem normal_slots_needed : ∀ k : Fin 4, memberOn (dropNormal k) (spike k) ∧
    ¬ LegalEq (spike k) := by
  intro k
  refine ⟨?_, spike_not_legalEq k⟩
  revert k; decide +kernel

theorem membership_zero_false : ¬ ∀ c ∈ Cand, memberOn zeroSuite c ↔ LegalEq c := by
  intro h
  exact spike_not_legalEq 1 ((h _ (mem_Cand _)).1 (by decide +kernel))

theorem echo_recovers_schedule : ∀ s ∈ Adm, ∀ n : Fin 4,
    decode (run s.toRaw n allNormal) = decR s.toRaw n ∧
      (run s.toRaw n allNormal).word = (reqs (decR s.toRaw n)).map Op.arg :=
  fun s _ n => echo_recovers_schedule_cand s.toRaw n

theorem committing_stop_in_word : ∀ (n : Fin 4) (a b : Bool),
    run (.refuse a) n allNormal = ⟨.refused, [a], leaseStart + 1, some 1⟩ ∧
    run (.fault a) n allNormal = ⟨.fault, [a], leaseStart + 1, none⟩ ∧
    run (Src.app b (some (.refuseAfterAppend a)) (some (.refuseAfterAppend a))).toRaw n
      allNormal = ⟨.refused, [b, a], leaseStart + 2, some 2⟩ ∧
    run (Src.app b (some (.faultAfterAppend a)) (some (.faultAfterAppend a))).toRaw n
      allNormal = ⟨.fault, [b, a], leaseStart + 2, none⟩ := by
  decide +kernel

/-- One append, then return. -/
def oneShot (a : Bool) : Raw := (Src.app a none none).toRaw

theorem lease_counts_entries : ∀ (n : Fin 4) (a : Bool),
    run (oneShot a) n refuseFirst = ⟨.allowance, [], leaseStart + 1, some 0⟩ ∧
    run (oneShot a) n allNormal = ⟨.ret, [a], leaseStart + 1, some 1⟩ := by
  decide +kernel

theorem allowance_before_epoch : ∀ (n : Fin 4) (a : Bool),
    (go n.val ((oneShot a).tableAt n) refuseFirst n.val 2 [] [] leaseStart).tag = .allowance ∧
    (go n.val ((oneShot a).tableAt n) allNormal n.val 2 [] [] leaseStart) =
      ⟨.epoch, [], leaseStart + 1, some 0⟩ := by
  decide +kernel

end Minerva.Affect.TrajectoryRenewalMembership

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.go' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.go

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.run

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.mem_Adm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.mem_Adm

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.mem_Cand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.mem_Cand

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.adm_count' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.adm_count

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.cand_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.cand_count

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.adm_nodup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.adm_nodup

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.cand_code' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.cand_code

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.cand_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.cand_nodup

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.adm_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.adm_sub

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.epoch_silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.epoch_silent

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.suite_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.suite_legal

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.run_eq_of_decR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.run_eq_of_decR

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.echo_recovers_schedule_cand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.echo_recovers_schedule_cand

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.decR_of_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.decR_of_normal

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.normal_iff_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.normal_iff_all

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.memberOn_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.memberOn_iff

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.member_iff_every_provider' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.member_iff_every_provider

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.legalEq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.legalEq_iff

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.membership_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.membership_iff

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.stop_slot_inert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.stop_slot_inert

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.src_coherent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.src_coherent

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.coherent_iff_toSrc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.coherent_iff_toSrc

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.toSrc_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.toSrc_sound

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.adm_delivered_only' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.adm_delivered_only

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.member_iff_toSrc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.member_iff_toSrc

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.accepted_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.accepted_count

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.hidden_reader_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.hidden_reader_rejected

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.peek_word_lengths' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.peek_word_lengths

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.init_realizes_peek' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.init_realizes_peek

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.init_from_twoState' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.init_from_twoState

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.initializer_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.initializer_rejected

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.parity_root_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.parity_root_rejected

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.normal_slots_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.normal_slots_needed

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.membership_zero_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.membership_zero_false

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.echo_recovers_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.echo_recovers_schedule

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.committing_stop_in_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.committing_stop_in_word

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.lease_counts_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.lease_counts_entries

/-- info: 'Minerva.Affect.TrajectoryRenewalMembership.allowance_before_epoch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRenewalMembership.allowance_before_epoch
