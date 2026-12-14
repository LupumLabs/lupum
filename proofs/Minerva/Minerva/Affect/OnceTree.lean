import Minerva.Affect.OnceEta
import Minerva.Affect.OnceRootEntry

set_option autoImplicit false

/-!
# The one-shot machine: absorbing finality, dead open bits, unread bodies

Four facts about the machine of `Minerva.Affect.OnceEta` and its fuelled run `Examples.runT`.

* `runT_done`: from an absorbing outcome, `n` steps with `n` at least the stack length keep
  the outcome, emit nothing and halt. `abortStep` pops one frame and keeps the control,
  silently; induction on the fuel. Every variant.
* `step_allOpen`: under `returns`, `step` commutes with opening every label (`Cfg.allOpen`),
  once both results are opened. The only reader of `isOpen` is `openKeys`, in `fault`, whose
  stranded set is `[]` under `returns`; every other heap access commutes with opening every
  entry. Case analysis on the step, as in `eval_erase`. Every mode and register discipline.
* `step_setBody`: if entry `k` exists and the step does not accept `k` at port `p`
  (`Cfg.acceptsAt`), `step` commutes with replacing the `p`-body of `k` (`Cfg.setBody`). The
  only reader of a body is the accepting branch of `reqStep`. The bound on `k` is used at
  `make`, where appending keeps index `k`; without it the statement fails there. Every variant.
* `port_decomposition`: if entry `k` exists and on the run every acceptance of `k` at port `q`
  comes after an acceptance of `k`, replacing the `q`-body of `k` changes the run only in that
  body. `runT_setBody` is `step_setBody` along the run (the heap never shrinks, so the bound
  persists), and no configuration after an acceptance of `k` accepts `k` again, by the
  permission of `OnceRootEntry` (`permit_step`). That covers `rollback`, whose revival happens
  only under an absorbing control, so no mode premise enters. Every variant.

Credit. `runT_done` is, for our outcomes, the analogue of a principle in print: terminal writes
are unobservable (Patrignani and Clarke, Computer Languages, Systems and Structures 42 (2015),
Example 8 and rule Trace-writeout-termination; cited). `step_allOpen`, `step_setBody` and
`port_decomposition` are specific to this machine: not found in print; ours.

Non-claims. Halting observation and contextual equivalence are defined in `OnceRun`; soundness
of the view tree is `OnceViewSound`. Completeness of the view tree is proved in `OnceViewProbe`
for sharing registers only. The closing-program form of `port_decomposition`, for two programs
`seq (make ..) K` that differ in one body, is not stated.
-/

namespace Minerva.Affect.OnceEta

/-- Open every label: set `isOpen` on every heap entry. -/
def Cfg.allOpen (d : Cfg) : Cfg := { d with heap := d.heap.map fun e => { e with isOpen := true } }

/-- Replace the `p`-body of heap entry `k` by `c` (no change when `k` is not allocated). -/
def Cfg.setBody (k : Nat) (p : Port) (c : Code) (d : Cfg) : Cfg :=
  { d with heap := d.heap.modify k fun e =>
      match p with
      | .force => { e with force := c }
      | .discard => { e with discard := c } }

/-- `d` accepts entry `k` at port `p`: it requests `k` at `p`, and `k` is live with guard `p`
open. -/
def Cfg.acceptsAt (d : Cfg) (k : Nat) (p : Port) : Prop :=
  d.ctl = .req p (.ord k) ∧ accepts d.heap p (.ord k) = true

/-! ## Absorbing finality -/

/-- Absorbing finality: from an absorbing outcome, `n` steps with `n` at least the stack length
keep the outcome, emit nothing and reach a halted configuration (every variant). -/
theorem runT_done (V : Variant) (d : Cfg) (a : Abs) (h : d.ctl = .done a)
    (n : Nat) (w : List Nat) (hn : d.stack.length ≤ n) :
    (Examples.runT V n d w).1.ctl = .done a ∧ (Examples.runT V n d w).2 = w ∧
    step V (Examples.runT V n d w).1 = none := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at h hn
  subst h
  induction n generalizing heap stack with
  | zero =>
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)]
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
      cases stack with
      | nil => exact ⟨rfl, rfl, rfl⟩
      | cons f s =>
          have hs : s.length ≤ n := by simpa using hn
          cases f with
          | seq k m => exact ih heap s hs
          | call saved => exact ih heap s hs
          | fw o => exact ih _ s hs

/-! ## Open bits are dead under `returns` -/

/-- The entry update of `Cfg.allOpen`. -/
private def opn (e : Entry) : Entry := { e with isOpen := true }

private theorem allOpen_eq : Cfg.allOpen = fun d => { d with heap := d.heap.map opn } := rfl

private theorem opn_comp : opn ∘ opn = opn := rfl

private theorem opn_live (e : Entry) : (opn e).live = e.live := rfl

private theorem opn_env (e : Entry) : (opn e).env = e.env := rfl

private theorem opn_guard (e : Entry) (q : Port) : (opn e).guard q = e.guard q := by
  cases q <;> rfl

private theorem opn_body (e : Entry) (q : Port) : (opn e).body q = e.body q := by
  cases q <;> rfl

private theorem map_opn_opn (H : List Entry) : (H.map opn).map opn = H.map opn := by
  simp [List.map_map, Function.comp_def, opn]

private theorem genAt_opn (H : List Entry) (priv : List Cell) (o : Owner) :
    genAt (H.map opn) priv o = genAt H priv o := by
  unfold genAt
  split
  · rename_i j _
    rw [List.getElem?_map]
    cases H[j]? <;> rfl
  · rfl

private theorem accepts_opn (H : List Entry) (q : Port) (o : Owner) :
    accepts (H.map opn) q o = accepts H q o := by
  cases o with
  | fwd => rfl
  | ord j =>
      simp only [accepts, List.getElem?_map]
      cases H[j]? with
      | none => rfl
      | some e => cases q <;> rfl

private theorem bumpGen_opn (H : List Entry) (r : Owner) :
    (bumpGen (H.map opn) r).map opn = (bumpGen H r).map opn := by
  cases r with
  | fwd => exact map_opn_opn H
  | ord j =>
      simp only [bumpGen, List.getElem?_map]
      cases H[j]? with
      | none => exact map_opn_opn H
      | some e => simp [List.map_set, opn_comp, opn]

private theorem unwindHeap_opn (V : Variant) (d : Cfg) (a : Abs) (o : Owner) :
    (unwindHeap V { d with heap := d.heap.map opn } a o).map opn =
      (unwindHeap V d a o).map opn := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  unfold unwindHeap
  by_cases hm : V.mode = .rollback
  · simp only [hm, if_true]
    cases a with
    | faulted X =>
        cases root priv o with
        | fwd => exact map_opn_opn heap
        | ord j =>
            by_cases hj : j ∈ X
            · simpa [hj] using map_opn_opn heap
            · simp only [hj, if_false, List.getElem?_map]
              cases heap[j]? with
              | none => exact map_opn_opn heap
              | some e => simp [List.map_set, opn_comp, opn]
    | _ => exact map_opn_opn heap
  · simpa [hm] using map_opn_opn heap

private theorem evalStep_opn {V : Variant} (hP : V.policy = .returns) (d : Cfg) (b : Code) :
    (evalStep V d b).map (Prod.map id Cfg.allOpen) =
      (evalStep V d.allOpen b).map (Prod.map id Cfg.allOpen) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  rw [allOpen_eq]
  cases b with
  | ret x => simp only [evalStep]; cases take V.share x regs <;> simp [tau, toWrong, opn_comp]
  | lit n => simp [evalStep, tau, opn_comp]
  | seq e b => simp [evalStep, tau, opn_comp]
  | case x l r =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => simp [toWrong, tau, opn_comp]
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> simp [tau, toWrong, opn_comp]
  | split x b =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => simp [toWrong, tau, opn_comp]
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> simp [tau, toWrong, opn_comp]
  | inl x => simp only [evalStep]; cases take V.share x regs <;> simp [tau, toWrong, opn_comp]
  | emit n => simp [evalStep, opn_comp]
  | make f g cap fOk dOk =>
      simp only [evalStep]
      cases takeMany V.share cap regs with
      | none => simp [toWrong, tau, opn_comp]
      | some q => simp [tau, opn_comp]
  | fwd x =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => simp [toWrong, tau, opn_comp]
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v with
          | own o =>
              simp only [tau, fwdHeap, newCell, genAt_opn, Option.map_some, Prod.map, id]
              by_cases hb : V.mode = .bump <;> simp [hb, bumpGen_opn, opn_comp]
          | _ => simp [tau, opn_comp]
  | req q x =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => simp [toWrong, tau, opn_comp]
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> simp [tau, toWrong, opn_comp]
  | close x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => simp [toWrong, tau, opn_comp]
      | some v =>
          cases v with
          | nat j =>
              simp only [List.getElem?_map]
              cases heap[j]? with
              | none => simp [toWrong, tau, opn_comp]
              | some e => simp [tau, List.map_set, opn_comp, opn]
          | _ => simp [toWrong, tau, opn_comp]
  | gen x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => simp [toWrong, tau, opn_comp]
      | some v =>
          cases v with
          | own o =>
              simp only
              cases root priv o with
              | fwd => simp [toWrong, tau, opn_comp]
              | ord j =>
                  simp only [List.getElem?_map]
                  cases heap[j]? with
                  | none => simp [toWrong, tau, opn_comp]
                  | some e => simp [tau, opn_comp, opn]
          | _ => simp [toWrong, tau, opn_comp]
  | rekey x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => simp [toWrong, tau, opn_comp]
      | some v =>
          cases v with
          | own o =>
              simp only
              cases root priv o with
              | fwd => simp [toWrong, tau, opn_comp]
              | ord j =>
                  simp only [List.getElem?_map]
                  cases heap[j]? with
                  | none => simp [toWrong, tau, opn_comp]
                  | some e => simp [tau, List.map_set, opn_comp, opn]
          | _ => simp [toWrong, tau, opn_comp]
  | refuse => simp [evalStep, tau, opn_comp]
  | fault fp => simp [evalStep, tau, opn_comp, hP, Policy.strand]
  | loop => simp [evalStep, tau, opn_comp]

/-- Open bits are dead under `returns`: `step` commutes with opening every label, once both
results are opened. -/
theorem step_allOpen {V : Variant} (hP : V.policy = .returns) (d : Cfg) :
    (step V d).map (Prod.map id Cfg.allOpen) =
      (step V d.allOpen).map (Prod.map id Cfg.allOpen) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval b => exact evalStep_opn hP _ b
  | val v =>
      rw [allOpen_eq]
      cases stack with
      | nil => rfl
      | cons f s => cases f <;> simp [step, retStep, tau, admin, opn_comp]
  | done a =>
      have hu := unwindHeap_opn V ⟨heap, priv, regs, .done a, stack⟩ a
      rw [allOpen_eq]
      cases stack with
      | nil => rfl
      | cons f s =>
          cases f with
          | seq => simp [step, abortStep, tau, opn_comp]
          | call => simp [step, abortStep, tau, opn_comp]
          | fw o => simp [step, abortStep, admin, hu]
  | req q o =>
      rw [allOpen_eq]
      cases o with
      | ord j =>
          simp only [step, reqStep, List.getElem?_map]
          cases heap[j]? with
          | none => simp [toWrong, tau, opn_comp]
          | some e =>
              simp only [Option.map_some, opn_live, opn_guard, opn_env, opn_body]
              split_ifs <;> simp [tau, reject, List.map_set, opn_comp, opn]
      | fwd n =>
          simp only [step, reqStep]
          cases priv[n]? with
          | none => simp [toWrong, tau, opn_comp]
          | some cl =>
              simp only [cellStep, accepts_opn, genAt_opn]
              split <;> (try split_ifs) <;> simp [tau, admin, opn_comp]

/-! ## A step reads a body only to run it -/

/-- The entry update of `Cfg.setBody`. -/
private def upd (p : Port) (c : Code) (e : Entry) : Entry :=
  match p with
  | .force => { e with force := c }
  | .discard => { e with discard := c }

private theorem setBody_eq (k : Nat) (p : Port) (c : Code) :
    Cfg.setBody k p c = fun d => { d with heap := d.heap.modify k (upd p c) } := by
  funext d; cases p <;> rfl

private theorem upd_gen (p : Port) (c : Code) (e : Entry) : (upd p c e).gen = e.gen := by
  cases p <;> rfl
private theorem upd_live (p : Port) (c : Code) (e : Entry) : (upd p c e).live = e.live := by
  cases p <;> rfl
private theorem upd_isOpen (p : Port) (c : Code) (e : Entry) : (upd p c e).isOpen = e.isOpen := by
  cases p <;> rfl
private theorem upd_env (p : Port) (c : Code) (e : Entry) : (upd p c e).env = e.env := by
  cases p <;> rfl
private theorem upd_guard (p q : Port) (c : Code) (e : Entry) :
    (upd p c e).guard q = e.guard q := by
  cases p <;> cases q <;> rfl
private theorem upd_body {p q : Port} (c : Code) (e : Entry) (h : q ≠ p) :
    (upd p c e).body q = e.body q := by
  cases p <;> cases q <;> first | rfl | exact absurd rfl h
private theorem upd_open (p : Port) (c : Code) (e : Entry) (b : Bool) :
    upd p c { e with isOpen := b } = { upd p c e with isOpen := b } := by
  cases p <;> rfl
private theorem upd_genSet (p : Port) (c : Code) (e : Entry) (g : Nat) :
    upd p c { e with gen := g } = { upd p c e with gen := g } := by
  cases p <;> rfl
private theorem upd_liveSet (p : Port) (c : Code) (e : Entry) (b : Bool) :
    upd p c { e with live := b } = { upd p c e with live := b } := by
  cases p <;> rfl

private theorem modify_append {k : Nat} {H : List Entry} (f : Entry → Entry) (x : Entry)
    (hk : k < H.length) : (H ++ [x]).modify k f = H.modify k f ++ [x] := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify, List.getElem?_append, List.length_modify]
  by_cases hi : i < H.length
  · simp [hi]
  · have : k ≠ i := by omega
    simp [hi, this]

private theorem modify_set (H : List Entry) (j k : Nat) (f : Entry → Entry) (y : Entry) :
    (H.set j y).modify k f = (H.modify k f).set j (if k = j then f y else y) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_modify, List.getElem?_set, List.length_modify]
  by_cases hji : j = i
  · subst hji
    by_cases hkj : k = j
    · subst hkj; split <;> simp
    · simp [hkj]
  · simp only [hji, if_false]

private theorem getElem?_upd (H : List Entry) (j k : Nat) (p : Port) (c : Code) :
    (H.modify k (upd p c))[j]? = H[j]?.map (fun e => if k = j then upd p c e else e) := by
  rw [List.getElem?_modify]; rfl

private theorem genAt_upd (H : List Entry) (priv : List Cell) (o : Owner) (k : Nat) (p : Port)
    (c : Code) : genAt (H.modify k (upd p c)) priv o = genAt H priv o := by
  unfold genAt
  split
  · rename_i j _
    rw [getElem?_upd]
    cases H[j]? with
    | none => rfl
    | some e => simp only [Option.map_some]; split <;> simp [upd_gen]
  · rfl

private theorem accepts_upd (H : List Entry) (q : Port) (o : Owner) (k : Nat) (p : Port)
    (c : Code) : accepts (H.modify k (upd p c)) q o = accepts H q o := by
  cases o with
  | fwd => rfl
  | ord j =>
      simp only [accepts, getElem?_upd]
      cases H[j]? with
      | none => rfl
      | some e => simp only [Option.map_some]; split <;> simp [upd_live, upd_guard]

private theorem openKeys_upd (H : List Entry) (k : Nat) (p : Port) (c : Code) :
    openKeys (H.modify k (upd p c)) = openKeys H := by
  unfold openKeys
  rw [List.length_modify]
  apply List.filter_congr
  intro j _
  rw [getElem?_upd]
  cases H[j]? with
  | none => rfl
  | some e => simp only [Option.map_some]; split <;> simp [upd_isOpen]

private theorem bumpGen_upd (H : List Entry) (r : Owner) (k : Nat) (p : Port) (c : Code) :
    bumpGen (H.modify k (upd p c)) r = (bumpGen H r).modify k (upd p c) := by
  cases r with
  | fwd => rfl
  | ord j =>
      simp only [bumpGen, getElem?_upd]
      cases H[j]? with
      | none => rfl
      | some e =>
          simp only [Option.map_some, modify_set]
          by_cases hkj : k = j <;> simp [hkj, upd_gen, upd_genSet]

private theorem unwindHeap_upd (V : Variant) (d : Cfg) (a : Abs) (o : Owner) (k : Nat) (p : Port)
    (c : Code) :
    unwindHeap V { d with heap := d.heap.modify k (upd p c) } a o =
      (unwindHeap V d a o).modify k (upd p c) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  unfold unwindHeap
  by_cases hm : V.mode = .rollback
  · simp only [hm, if_true]
    cases a with
    | faulted X =>
        cases root priv o with
        | fwd => rfl
        | ord j =>
            by_cases hj : j ∈ X
            · simp [hj]
            · simp only [hj, if_false, getElem?_upd]
              cases heap[j]? with
              | none => rfl
              | some e => by_cases hkj : k = j <;> simp [hkj, modify_set, upd_liveSet]
    | _ => rfl
  · simp [hm]

private theorem evalStep_upd (V : Variant) (d : Cfg) (k : Nat) (p : Port) (c : Code)
    (hk : k < d.heap.length) (b : Code) :
    (evalStep V d b).map (Prod.map id (Cfg.setBody k p c)) = evalStep V (d.setBody k p c) b := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  simp only at hk
  rw [setBody_eq]
  cases b with
  | ret x => simp only [evalStep]; cases take V.share x regs <;> rfl
  | lit n => rfl
  | seq e b => rfl
  | case x l r =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | split x b =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | inl x => simp only [evalStep]; cases take V.share x regs <;> rfl
  | emit n => rfl
  | make f g cap fOk dOk =>
      simp only [evalStep]
      cases takeMany V.share cap regs with
      | none => rfl
      | some q => simp [tau, modify_append _ _ hk]
  | fwd x =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q =>
          obtain ⟨v, rs⟩ := q
          cases v with
          | own o =>
              simp only [tau, fwdHeap, newCell, genAt_upd, Option.map_some, Prod.map, id]
              by_cases hb : V.mode = .bump <;> simp [hb, bumpGen_upd]
          | _ => rfl
  | req q x =>
      simp only [evalStep]
      cases take V.share x regs with
      | none => rfl
      | some q => obtain ⟨v, rs⟩ := q; cases v <;> rfl
  | close x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | nat j =>
              simp only [getElem?_upd]
              cases heap[j]? with
              | none => rfl
              | some e => by_cases hkj : k = j <;> simp [hkj, tau, modify_set, upd_open]
          | _ => rfl
  | gen x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only
              cases root priv o with
              | fwd => rfl
              | ord j =>
                  simp only [getElem?_upd]
                  cases heap[j]? with
                  | none => rfl
                  | some e => by_cases hkj : k = j <;> simp [hkj, tau, upd_gen]
          | _ => rfl
  | rekey x =>
      simp only [evalStep]
      cases regs[x]? with
      | none => rfl
      | some v =>
          cases v with
          | own o =>
              simp only
              cases root priv o with
              | fwd => rfl
              | ord j =>
                  simp only [getElem?_upd]
                  cases heap[j]? with
                  | none => rfl
                  | some e =>
                      by_cases hkj : k = j <;> simp [hkj, tau, modify_set, upd_genSet, upd_gen]
          | _ => rfl
  | refuse => rfl
  | fault fp => simp [evalStep, tau, openKeys_upd]
  | loop => rfl

/-- A step reads a body only to run it: if entry `k` exists and the step does not accept `k` at
port `p`, then `step` commutes with replacing the `p`-body of `k`. -/
theorem step_setBody {V : Variant} (d : Cfg) (k : Nat) (p : Port) (c : Code)
    (hk : k < d.heap.length)
    (h : ¬ (d.ctl = .req p (.ord k) ∧ accepts d.heap p (.ord k) = true)) :
    (step V d).map (Prod.map id (Cfg.setBody k p c)) = step V (d.setBody k p c) := by
  rcases d with ⟨heap, priv, regs, ctl, stack⟩
  cases ctl with
  | eval b => exact evalStep_upd V _ k p c hk b
  | val v =>
      rw [setBody_eq]
      cases stack with
      | nil => rfl
      | cons f s => cases f <;> rfl
  | done a =>
      have hu := unwindHeap_upd V ⟨heap, priv, regs, .done a, stack⟩ a
      rw [setBody_eq]
      cases stack with
      | nil => rfl
      | cons f s =>
          cases f with
          | seq => rfl
          | call => rfl
          | fw o => simp [step, abortStep, admin, hu]
  | req q o =>
      rw [setBody_eq]
      cases o with
      | ord j =>
          simp only [step, reqStep, getElem?_upd]
          cases he : heap[j]? with
          | none => rfl
          | some e =>
              by_cases hkj : k = j
              · subst hkj
                by_cases hacc : e.live = true ∧ e.guard q = true
                · have hqp : q ≠ p := by
                    rintro rfl
                    exact h ⟨rfl, by simp [accepts, he, hacc.1, hacc.2]⟩
                  simp [hacc.1, hacc.2, tau, modify_set, upd_live, upd_guard, upd_env,
                    upd_body c e hqp, upd_liveSet]
                · by_cases hl : e.live = true
                  · have hg : e.guard q = false := by simpa [hl] using hacc
                    simp [hl, hg, tau, upd_live, upd_guard]
                  · simp [hl, tau, upd_live]
              · simp only [hkj, if_false, Option.map_some]
                by_cases hl : e.live = true
                · by_cases hg : e.guard q = true
                  · simp [hl, hg, tau, modify_set, hkj]
                  · simp [hl, hg, tau]
                · simp [hl, tau]
      | fwd n =>
          simp only [step, reqStep]
          cases priv[n]? with
          | none => rfl
          | some cl =>
              simp only [cellStep, accepts_upd, genAt_upd]
              split <;> (try split_ifs) <;> rfl

/-! ## Port decomposition: the port accepted first -/

/-- The events after one step with label `l`. -/
private def ev (l : Option Lab) (w : List Nat) : List Nat :=
  match l with
  | some (.emit e) => w ++ [e]
  | _ => w

private theorem runT_succ {V : Variant} {d d' : Cfg} {l : Option Lab} (n : Nat) (w : List Nat)
    (hs : step V d = some (l, d')) :
    Examples.runT V (n + 1) d w = Examples.runT V n d' (ev l w) := by
  rcases l with _ | _ | e <;> simp [Examples.runT, hs, ev]

private theorem runT_halt {V : Variant} {d : Cfg} (n : Nat) (w : List Nat) (hs : step V d = none) :
    Examples.runT V n d w = (d, w) := by
  cases n <;> simp [Examples.runT, hs]

private theorem runT_add (V : Variant) (m n : Nat) (d : Cfg) (w : List Nat) :
    Examples.runT V (m + n) d w =
      Examples.runT V n (Examples.runT V m d w).1 (Examples.runT V m d w).2 := by
  induction m generalizing d w with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
      cases hs : step V d with
      | none => rw [runT_halt _ _ hs, runT_halt _ _ hs, runT_halt _ _ hs]
      | some r =>
          obtain ⟨l, d'⟩ := r
          rw [Nat.succ_add, runT_succ _ _ hs, runT_succ _ _ hs, ih]

private theorem unwindHeap_length (V : Variant) (d : Cfg) (a : Abs) (o : Owner) :
    (unwindHeap V d a o).length = d.heap.length := by
  unfold unwindHeap
  split
  · split
    · split
      · rfl
      · split <;> simp
    · rfl
  · rfl

/-- A step never shrinks the heap. -/
private theorem heap_length_step {V : Variant} {d d' : Cfg} {l : Option Lab}
    (h : step V d = some (l, d')) : d.heap.length ≤ d'.heap.length := by
  rcases OnceRootEntry.heap_cases V h with h1 | ⟨e, -, h1⟩ | ⟨j, e, e', -, -, h1⟩ |
      ⟨p, j, e, -, -, -, -, h1⟩ | ⟨-, a, hc⟩
  · rw [h1]
  · rw [h1]; simp
  · rw [h1, List.length_set]
  · rw [h1, List.length_set]
  · rcases d with ⟨heap, priv, regs, ctl, stack⟩
    simp only at hc
    subst hc
    cases stack with
    | nil => simp [step, abortStep] at h
    | cons f s =>
        cases f <;>
          simp only [step, abortStep, tau, admin, Option.some.injEq, Prod.mk.injEq] at h <;>
          obtain ⟨-, rfl⟩ := h
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact Nat.le_of_eq (unwindHeap_length V _ a _).symm

/-- `step_setBody` along a run: if no configuration of the run accepts `k` at `q`, replacing the
`q`-body of `k` commutes with the run. -/
theorem runT_setBody (V : Variant) (d : Cfg) (k : Nat) (q : Port) (c : Code)
    (hk : k < d.heap.length) (n : Nat) (w : List Nat)
    (h : ∀ i < n, ¬ (Examples.runT V i d w).1.acceptsAt k q) :
    Examples.runT V n (d.setBody k q c) w =
      Prod.map (Cfg.setBody k q c) id (Examples.runT V n d w) := by
  induction n generalizing d w with
  | zero => rfl
  | succ n ih =>
      have hs := step_setBody (V := V) d k q c hk (h 0 (Nat.zero_lt_succ n))
      cases hstep : step V d with
      | none =>
          rw [hstep] at hs
          rw [runT_halt _ _ hstep, runT_halt _ _ hs.symm]
          rfl
      | some r =>
          obtain ⟨l, d'⟩ := r
          rw [hstep] at hs
          rw [runT_succ _ _ hstep, runT_succ _ _ hs.symm]
          refine ih d' (Nat.lt_of_lt_of_le hk (heap_length_step hstep)) (ev l w) fun i hi => ?_
          have := h (i + 1) (Nat.succ_lt_succ hi)
          rwa [runT_succ _ _ hstep] at this

/-- An acceptance is a counted entry of `OnceRootEntry`. -/
private theorem acceptsAt_isAccepted {d : Cfg} {k : Nat} {p : Port} (h : d.acceptsAt k p) :
    OnceRootEntry.isAccepted k d = true := by
  simp [OnceRootEntry.isAccepted, h.1, h.2]

/-- The permission of `k` never rises along a run. -/
private theorem permit_runT (V : Variant) (k i : Nat) (d : Cfg) (w : List Nat) :
    OnceRootEntry.permit k (Examples.runT V i d w).1 ≤ OnceRootEntry.permit k d := by
  induction i generalizing d w with
  | zero => exact Nat.le_refl _
  | succ i ih =>
      cases hs : step V d with
      | none => rw [runT_halt _ _ hs]
      | some r =>
          obtain ⟨l, d'⟩ := r
          rw [runT_succ _ _ hs]
          have := OnceRootEntry.permit_step V k hs
          exact Nat.le_trans (ih d' _) (by omega)

/-- After an acceptance of `k` the run never accepts `k` again (every variant). -/
private theorem no_second_acceptance (V : Variant) (d : Cfg) (w : List Nat) (k : Nat)
    {i j : Nat} (hji : j < i) {p q : Port} (hj : (Examples.runT V j d w).1.acceptsAt k p) :
    ¬ (Examples.runT V i d w).1.acceptsAt k q := by
  intro hi
  obtain ⟨p', e, -, -, hs⟩ := OnceRootEntry.accepted_enters V (acceptsAt_isAccepted hj)
  have hkill := OnceRootEntry.permit_step V k hs
  rw [acceptsAt_isAccepted hj, if_pos rfl] at hkill
  have hle := OnceRootEntry.permit_le_one k (Examples.runT V j d w).1
  obtain ⟨p'', e', -, -, hs'⟩ := OnceRootEntry.accepted_enters V (acceptsAt_isAccepted hi)
  have hneed := OnceRootEntry.permit_step V k hs'
  rw [acceptsAt_isAccepted hi, if_pos rfl] at hneed
  have hrun : Examples.runT V i d w = Examples.runT V (i - (j + 1))
      (OnceRootEntry.enter (Examples.runT V j d w).1 k e p')
      (ev (some .tau) (Examples.runT V j d w).2) := by
    rw [show i = j + (i - (j + 1) + 1) by omega, runT_add, runT_succ _ _ hs]
    congr 1; omega
  have hmono := permit_runT V k (i - (j + 1)) (OnceRootEntry.enter (Examples.runT V j d w).1 k e p')
    (ev (some .tau) (Examples.runT V j d w).2)
  rw [← hrun] at hmono
  omega

/-- Port decomposition: if entry `k` exists and on the run of `d` every acceptance of `k` at port
`q` comes after an acceptance of `k` (so `q` is not the port accepted first, or `k` is never
accepted), then replacing the `q`-body of `k` changes the run only in that body: the same
controls and the same events, so the same observation (every variant). -/
theorem port_decomposition (V : Variant) (d : Cfg) (k : Nat) (q : Port) (c : Code)
    (hk : k < d.heap.length) (n : Nat) (w : List Nat)
    (hfirst : ∀ i < n, (Examples.runT V i d w).1.acceptsAt k q →
      ∃ j < i, ∃ p, (Examples.runT V j d w).1.acceptsAt k p) :
    Examples.runT V n (d.setBody k q c) w =
      Prod.map (Cfg.setBody k q c) id (Examples.runT V n d w) := by
  refine runT_setBody V d k q c hk n w fun i hi hacc => ?_
  obtain ⟨j, hji, p, hj⟩ := hfirst i hi hacc
  exact no_second_acceptance V d w k hji hj hacc

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.Cfg.allOpen' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.allOpen

/-- info: 'Minerva.Affect.OnceEta.Cfg.setBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.setBody

/-- info: 'Minerva.Affect.OnceEta.Cfg.acceptsAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Cfg.acceptsAt

/-- info: 'Minerva.Affect.OnceEta.runT_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.runT_done

/-- info: 'Minerva.Affect.OnceEta.step_allOpen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_allOpen

/-- info: 'Minerva.Affect.OnceEta.step_setBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.step_setBody

/-- info: 'Minerva.Affect.OnceEta.runT_setBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.runT_setBody

/-- info: 'Minerva.Affect.OnceEta.port_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.port_decomposition
