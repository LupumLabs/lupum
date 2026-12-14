import Minerva.Transition.AdapterClock
import Mathlib.Computability.TuringMachine.ToPartrec

set_option autoImplicit false

/-!
# A universal source for Theorem N

 over the generic adapter model, continued from `Minerva.Transition.AdapterClock`. This
module gives one fixed TM0 machine over `Bool` with a finite control, a computable input
map, `Universal`, and `ClockComputable`. Thus `SourceExists` holds, and `TheoremN` has
content.

The route is the Mathlib chain, with one step that Mathlib states without an evaluation
theorem. (1) Code bridge: one `ToPartrec.Code` `univ` evaluates `Nat.Partrec.Code.eval` at
input 0 on the code number. (2) TM2: `PartrecToTM2.tr` runs `univ` (`PartrecToTM2.tr_eval`).
(3) TM1 over the chain alphabet: `TM2to1.tr` (`TM2to1.tr_eval_dom`). (4) TM1 over `Bool`:
`TM1to1.tr` with a block code of the chain alphabet. Mathlib gives only
`TM1to1.tr_respects`; the evaluation domain follows here from it and
`StateTransition.tr_eval_dom`. (5) TM0: `TM1to0.tr` (`TM1to0.tr_eval`). (6) First halt: the
domain of `TM0.eval` is the existence of a first halt (`eval_dom_iff`). (7) Reification:
`reify` renames the finite support of the TM0 machine to `Fin n`; the first halts and their
times do not change. Only the evaluation domain moves through steps (1) to (5). The step
counts of the chain do not matter: `FirstHalt` and the clock `haltedBy` count the steps of
the fixed machine itself.

Reference. The chain and the codes are the Mathlib computability library of Mario Carneiro.
For the partial recursive codes, `Primrec`, `Partrec`, and the halting problem, Mathlib cites
Mario Carneiro, *Formalizing computability theory via partial recursive functions*, ITP 2019,
LIPIcs 141, 12:1-12:17, DOI 10.4230/LIPIcs.ITP.2019.12 (key `carneiro2019`).

Definitions. `Source.univ` is the universal code. `Source.Λ2` is the label type of
`PartrecToTM2.tr`, with the start label of `univ` as its default. `Source.M2`, `Source.M1`,
`Source.M1b`, and `Source.M0` are the machines of steps (2) to (5). `Source.σ2` and
`Source.Γ2` are the internal state type and the stack alphabets of `M2`, and `Source.Γ1`,
`Source.Λ1`, `Source.Λ1b`, and `Source.Λ0` are the other alphabet and label types.
`Source.bw`, `Source.benc`, and `Source.bdec` are a block width and a block code of `Γ1` in
`Bool`, and `Source.blocks` codes a list. `Source.S1`, `Source.S1b`, and `Source.S0` are the
finite supports. `Source.inputOf` is the input map: the code number in binary on the main
stack, through `TM2to1.trInit`, in blocks. `Source.bstep` peels one binary digit,
`Source.mkCell` is one input cell of `trInit`, and `Source.markBottom` marks its bottom
cell. `Source.fintypeK'`, `Source.primcodableΓ'`, and `Source.primcodableΓ1` are local
instances: `Fintype` on the stack index type `K'`, and `Primcodable` on the stack symbols
`Γ'` and on `Γ1`. `SourceExistsFinite` is `SourceExists` with a finite control.
`SourceExistsPrimrec` is its primitive recursive form: the control `Fin n` with a start
control, a primitive recursive input map, `Universal`, and a clock that is primitive
recursive in the code and the bound.

Proofs. `reify`: a TM0 machine over `Bool` with a finite support has a copy over `Fin n`
with the same first halts at the same times, on every input. `Source.univ_dom`,
`Source.tm2_dom`, `Source.tm1_dom`, `Source.tm1to1_dom`, and `Source.tm0_dom` are the
domain equivalences of steps (1) to (5); `Source.tm2_init` and `Source.trCfg_init` match
the initial configurations. `Source.universal_M0` composes them with `eval_dom_iff`.
`Source.supports0` gives the finite support of `M0` through the supports of the chain.
`Source.primrec_trNat` and `Source.primrec_inputOf`: the binary numeral and the input map
are primitive recursive. `sourceExistsFinite` proves `SourceExistsFinite`, and
`sourceExists` proves `SourceExists`. `sourceExistsPrimrec` proves `SourceExistsPrimrec`
from `reify`, `Source.primrec_inputOf`, and `primrec_haltedBy`, and
`sourceExistsFinite_of_primrec` derives `SourceExistsFinite` from it. `theoremN_content` is
Theorem N with content: one source with a finite control, `Universal`, and
`ClockComputable`, whose hard family has no computable memory cutoff and is in the fragment
`HardShape` with the bound 1.

Stated, proof owed. Nothing. The module states `SourceExistsFinite` and
`SourceExistsPrimrec` and proves both.

Evaluations. The module carries none. The source is classical: `univ`, the block code, and
the reification come from choice, so the kernel does not run it.
-/

namespace Minerva.Transition.Adapter.Hard

open Turing

/-! ## Reification of a finite support -/

section Reify

/-- A TM0 machine over `Bool` with a finite support has a copy over `Fin n`, with the same
first halts at the same times, on every input. The start control of the copy is the image
of the old start control, and the tape alphabet does not change. -/
theorem reify {Λ : Type} [Inhabited Λ] (M : TM0.Machine Bool Λ) (S : Finset Λ)
    (ss : TM0.Supports M ↑S) :
    ∃ (n : ℕ) (_ : Inhabited (Fin n)) (M' : TM0.Machine Bool (Fin n)),
      ∀ inp t, FirstHalt M inp t ↔ FirstHalt M' inp t := by
  classical
  let e := S.equivFin
  have h0 : (default : Λ) ∈ S := ss.1
  let g₁ : Λ → Fin S.card := fun q => if h : q ∈ S then e ⟨q, h⟩ else e ⟨default, h0⟩
  let g₂ : Fin S.card → Λ := fun i => (e.symm i).1
  have g21 : ∀ q ∈ S, g₂ (g₁ q) = q := by
    intro q hq
    simp only [g₁, g₂, dif_pos hq, Equiv.symm_apply_apply]
  letI inst : Inhabited (Fin S.card) := ⟨g₁ default⟩
  let M' : TM0.Machine Bool (Fin S.card) := fun i a => (M (g₂ i) a).map (Prod.map g₁ id)
  let cm : TM0.Cfg Bool Λ → TM0.Cfg Bool (Fin S.card) := fun c => ⟨g₁ c.q, c.Tape⟩
  have hstep : ∀ c : TM0.Cfg Bool Λ, c.q ∈ S → TM0.step M' (cm c) = (TM0.step M c).map cm := by
    rintro ⟨q, T⟩ hq
    show (M' (g₁ q) T.head).map _ = ((M q T.head).map _).map cm
    simp only [M', g21 q hq, Option.map_map]
    cases M q T.head with
    | none => rfl
    | some x =>
      obtain ⟨q', s⟩ := x
      cases s <;> rfl
  have hrun : ∀ inp k, (run M inp k).q ∈ S ∧ run M' inp k = cm (run M inp k) := by
    intro inp k
    induction k with
    | zero => exact ⟨h0, rfl⟩
    | succ k ih =>
      obtain ⟨hq, he⟩ := ih
      rw [run_succ, run_succ, he]
      cases hc : TM0.step M (run M inp k) with
      | none =>
        have e1 : next M (run M inp k) = run M inp k := by unfold next; rw [hc]; rfl
        have e2 : next M' (cm (run M inp k)) = cm (run M inp k) := by
          unfold next; rw [hstep _ hq, hc]; rfl
        rw [e1, e2]
        exact ⟨hq, rfl⟩
      | some d =>
        have e1 : next M (run M inp k) = d := by unfold next; rw [hc]; rfl
        have e2 : next M' (cm (run M inp k)) = cm d := by
          unfold next; rw [hstep _ hq, hc]; rfl
        rw [e1, e2]
        exact ⟨TM0.step_supports M ss (Option.mem_def.mpr hc) hq, rfl⟩
  have hmap : ∀ inp k, TM0.step M' (run M' inp k) = (TM0.step M (run M inp k)).map cm := by
    intro inp k
    rw [(hrun inp k).2, hstep _ (hrun inp k).1]
  refine ⟨S.card, inst, M', fun inp t => ?_⟩
  unfold FirstHalt
  simp only [hmap, Option.isNone_map, Option.isSome_map]

end Reify

namespace Source

/-! ## Step (1): the code bridge -/

/-- The stacks of `PartrecToTM2` form a finite type. Mathlib derives no `Fintype` instance
for `K'`; this one is local to the module. -/
local instance fintypeK' : Fintype PartrecToTM2.K' :=
  ⟨{.main, .rev, .aux, .stack}, fun x => by cases x <;> simp⟩

/-- One `ToPartrec` code evaluates the universal function at input 0 on the code number. -/
theorem exists_univ_code : ∃ u : ToPartrec.Code, ∀ a : ℕ,
    u.eval [a] = pure <$> Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a) 0 := by
  have hf : Partrec fun a : ℕ => Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a) 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  obtain ⟨u, hu⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  exact ⟨u, fun a => hu ⟨[a], rfl⟩⟩

/-- The universal code, chosen once. -/
noncomputable def univ : ToPartrec.Code := Classical.choose exists_univ_code

/-- The evaluation of the universal code. -/
theorem univ_eval (a : ℕ) :
    univ.eval [a] = pure <$> Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code a) 0 :=
  Classical.choose_spec exists_univ_code a

/-- Step (1): `univ` on the code number of `c` halts exactly when `c` halts on input 0. -/
theorem univ_dom (c : Nat.Partrec.Code) :
    (univ.eval [Encodable.encode c]).Dom ↔ (c.eval 0).Dom := by
  rw [univ_eval, Denumerable.ofNat_encode]
  exact Iff.rfl

/-! ## Step (2): TM2 -/

/-- The label type of `PartrecToTM2.tr`, as a new name with its own default. -/
def Λ2 : Type := PartrecToTM2.Λ'

/-- The default label of `Λ2` is the start label of `univ`. -/
noncomputable instance instInhabitedΛ2 : Inhabited Λ2 :=
  ⟨PartrecToTM2.trNormal univ PartrecToTM2.Cont'.halt⟩

/-- The internal state type of `PartrecToTM2.tr`. -/
abbrev σ2 : Type := Option PartrecToTM2.Γ'

/-- The stack alphabets of `PartrecToTM2.tr`. -/
abbrev Γ2 : PartrecToTM2.K' → Type := fun _ => PartrecToTM2.Γ'

/-- The TM2 machine: `PartrecToTM2.tr` over the label type `Λ2`. -/
def M2 : Λ2 → TM2.Stmt Γ2 Λ2 σ2 := PartrecToTM2.tr

/-- The start configuration of `TM2.eval` for `M2` is `PartrecToTM2.init univ v`. -/
theorem tm2_init (v : List ℕ) :
    (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList v) : TM2.Cfg Γ2 Λ2 σ2) =
      PartrecToTM2.init univ v := by
  unfold TM2.init PartrecToTM2.init
  congr 1
  funext k
  cases k <;> rfl

/-- Step (2): the TM2 machine halts on the code number of `c` exactly when `c` halts on
input 0. -/
theorem tm2_dom (c : Nat.Partrec.Code) :
    (TM2.eval M2 PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c])).Dom ↔
      (c.eval 0).Dom := by
  unfold TM2.eval
  rw [tm2_init]
  show (StateTransition.eval (TM2.step PartrecToTM2.tr)
    (PartrecToTM2.init univ [Encodable.encode c])).Dom ↔ _
  rw [PartrecToTM2.tr_eval]
  exact univ_dom c

/-! ## Step (3): TM1 over the chain alphabet -/

/-- The alphabet of `TM2to1.tr` for `M2`. -/
abbrev Γ1 : Type := TM2to1.Γ' PartrecToTM2.K' Γ2

/-- The label type of `TM2to1.tr` for `M2`. -/
abbrev Λ1 : Type := TM2to1.Λ' PartrecToTM2.K' Γ2 Λ2 σ2

/-- The TM1 machine over `Γ1`. -/
def M1 : Λ1 → TM1.Stmt Γ1 Λ1 σ2 := TM2to1.tr M2

/-- Step (3): the TM1 machine over `Γ1` halts on the initial tape of `c` exactly when `c`
halts on input 0. -/
theorem tm1_dom (c : Nat.Partrec.Code) :
    (TM1.eval M1 (TM2to1.trInit PartrecToTM2.K'.main
      (PartrecToTM2.trList [Encodable.encode c]))).Dom ↔ (c.eval 0).Dom :=
  (TM2to1.tr_eval_dom M2 _ _).trans (tm2_dom c)

/-! ## Step (4): TM1 over `Bool` -/

/-- A block code of `Γ1` in `Bool` that sends the blank to the blank block. -/
theorem exists_bool_code : ∃ (n : ℕ) (enc : Γ1 → List.Vector Bool n)
    (dec : List.Vector Bool n → Γ1),
    enc default = List.Vector.replicate n false ∧ ∀ a, dec (enc a) = a :=
  TM1to1.exists_enc_dec

/-- The block width. -/
noncomputable def bw : ℕ := Classical.choose exists_bool_code

/-- The block encoder. -/
noncomputable def benc : Γ1 → List.Vector Bool bw :=
  Classical.choose (Classical.choose_spec exists_bool_code)

/-- The block decoder. -/
noncomputable def bdec : List.Vector Bool bw → Γ1 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec exists_bool_code))

/-- The blank block. -/
theorem benc0 : benc default = List.Vector.replicate bw false :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_bool_code))).1

/-- The decoder inverts the encoder. -/
theorem bencdec : ∀ a, bdec (benc a) = a :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_bool_code))).2

/-- The label type of `TM1to1.tr` for `M1`. -/
abbrev Λ1b : Type := TM1to1.Λ' Γ1 Λ1 σ2

/-- The TM1 machine over `Bool`. -/
noncomputable def M1b : Λ1b → TM1.Stmt Bool Λ1b σ2 := TM1to1.tr benc bdec M1

/-- The block code of a list over `Γ1`. -/
noncomputable def blocks (l : List Γ1) : List Bool := l.flatMap fun a => (benc a).toList

/-- The block code of the initial configuration over `Γ1` is the initial configuration over
`Bool` on the blocks. -/
theorem trCfg_init (l : List Γ1) :
    TM1to1.trCfg benc benc0 (TM1.init l : TM1.Cfg Γ1 Λ1 σ2) = TM1.init (blocks l) := by
  simp only [TM1to1.trCfg, TM1.init, Option.map_some]
  congr 1
  rw [Tape.mk₁, Tape.mk₂, TM1to1.trTape_mk', TM1to1.trTape']
  simp only [ListBlank.flatMap_mk, List.flatMap_nil]
  rfl

/-- Step (4): the TM1 machine over `Bool` halts on the blocks of `l` exactly when the TM1
machine over `Γ1` halts on `l`. It follows from `TM1to1.tr_respects` and
`StateTransition.tr_eval_dom`. -/
theorem tm1to1_dom (l : List Γ1) : (TM1.eval M1b (blocks l)).Dom ↔ (TM1.eval M1 l).Dom := by
  unfold TM1.eval
  rw [← trCfg_init]
  exact StateTransition.tr_eval_dom (TM1to1.tr_respects bdec M1 bencdec) rfl

/-! ## Step (5): TM0, and step (6): the first halt -/

/-- The label type of `TM1to0.tr` for `M1b`. -/
abbrev Λ0 : Type := TM1to0.Λ' M1b

/-- The TM0 machine over `Bool`. Its control type is infinite; `reify` renames its finite
support. -/
noncomputable def M0 : TM0.Machine Bool Λ0 := TM1to0.tr M1b

/-- Step (5): the TM0 machine and the TM1 machine over `Bool` have the same evaluation
domain. -/
theorem tm0_dom (l : List Bool) : (TM0.eval M0 l).Dom ↔ (TM1.eval M1b l).Dom := by
  rw [M0, TM1to0.tr_eval]

/-- The input map: the code number in binary on the main stack, through `TM2to1.trInit`,
in blocks. -/
noncomputable def inputOf (c : Nat.Partrec.Code) : List Bool :=
  blocks (TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c]))

/-- `Universal` for `M0`, through steps (1) to (6). -/
theorem universal_M0 (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ ∃ t, FirstHalt M0 (inputOf c) t := by
  rw [← eval_dom_iff, tm0_dom, inputOf, tm1to1_dom, tm1_dom]

/-! ## The finite supports -/

/-- The support of `M2`. -/
theorem supports2 : TM2.Supports M2 (PartrecToTM2.codeSupp univ PartrecToTM2.Cont'.halt) :=
  PartrecToTM2.tr_supports univ _

/-- The finite support of `M1`. -/
noncomputable def S1 : Finset Λ1 :=
  TM2to1.trSupp M2 (PartrecToTM2.codeSupp univ PartrecToTM2.Cont'.halt)

/-- `S1` supports `M1`. -/
theorem supports1 : TM1.Supports M1 S1 := TM2to1.tr_supports M2 supports2

/-- The finite support of `M1b`. -/
noncomputable def S1b : Finset Λ1b := TM1to1.trSupp M1 S1

/-- `S1b` supports `M1b`. -/
theorem supports1b : TM1.Supports M1b S1b := TM1to1.tr_supports benc bdec M1 supports1

/-- The finite support of `M0`. -/
noncomputable def S0 : Finset Λ0 := TM1to0.trStmts M1b S1b

/-- `S0` supports `M0`. -/
theorem supports0 : TM0.Supports M0 ↑S0 := TM1to0.tr_supports M1b supports1b

/-! ## The input map is primitive recursive -/

section InputMap

open PartrecToTM2 (Γ' trNat trList)

/-- A primcodable structure on the stack symbols, by a classical bijection with `Fin`. It
is local to the module. -/
noncomputable local instance primcodableΓ' : Primcodable Γ' :=
  Primcodable.ofEquiv (Fin (Fintype.card Γ')) (Fintype.equivFin Γ')

/-- A primcodable structure on `Γ1`, by a classical bijection with `Fin`. It is local to the
module. -/
noncomputable local instance primcodableΓ1 : Primcodable Γ1 :=
  Primcodable.ofEquiv (Fin (Fintype.card Γ1)) (Fintype.equivFin Γ1)

/-- One binary digit, the least significant first. At 0 it stutters. -/
def bstep (p : ℕ × List Γ') : ℕ × List Γ' :=
  bif p.1 == 0 then p else (p.1.div2, p.2 ++ [bif p.1.bodd then Γ'.bit1 else Γ'.bit0])

/-- A nonzero number has a nonzero binary numeral. -/
theorem num_ofNat'_ne_zero {k : ℕ} (hk : k ≠ 0) : Num.ofNat' k ≠ 0 := by
  intro h
  apply hk
  have h1 := Num.to_of_nat k
  rw [← Num.ofNat'_eq, h] at h1
  exact h1.symm

/-- `trNat` of a nonzero number starts with its least significant digit. -/
theorem trNat_bit (m : ℕ) (hm : m ≠ 0) :
    trNat m = (bif m.bodd then Γ'.bit1 else Γ'.bit0) :: trNat m.div2 := by
  have hdec := Nat.bit_bodd_div2 m
  conv_lhs => rw [← hdec]
  rw [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit, trNat, ← Num.ofNat'_eq]
  cases hb : m.bodd
  · have hd : m.div2 ≠ 0 := by
      intro h
      apply hm
      rw [← hdec, hb, h]
      rfl
    have hne := num_ofNat'_ne_zero hd
    rcases hk : Num.ofNat' m.div2 with _ | p
    · exact absurd hk hne
    · rfl
  · rcases Num.ofNat' m.div2 with _ | p <;> rfl

/-- `k` digit steps from a number at most `k` append its numeral. -/
theorem bstep_iterate (k : ℕ) :
    ∀ m (acc : List Γ'), m ≤ k → bstep^[k] (m, acc) = (0, acc ++ trNat m) := by
  induction k with
  | zero =>
    intro m acc h
    obtain rfl : m = 0 := by omega
    simp
  | succ k ih =>
    intro m acc h
    rw [Function.iterate_succ_apply]
    by_cases hm : m = 0
    · subst hm
      have h0 : bstep (0, acc) = (0, acc) := rfl
      rw [h0]
      exact ih 0 acc (Nat.zero_le _)
    · have hs : bstep (m, acc) = (m.div2, acc ++ [bif m.bodd then Γ'.bit1 else Γ'.bit0]) := by
        show (bif m == 0 then _ else _) = _
        rw [beq_false_of_ne hm]
        rfl
      have hlt := Nat.binaryRec_decreasing hm
      rw [hs, ih _ _ (by omega), trNat_bit m hm, List.append_assoc]
      rfl

/-- `trNat n` is the result of `n` digit steps. -/
theorem trNat_eq_iterate (n : ℕ) : trNat n = (bstep^[n] (n, [])).2 := by
  rw [bstep_iterate n n [] le_rfl]
  rfl

/-- The digit step is primitive recursive. -/
theorem primrec_bstep : Primrec bstep := by
  have hdig : Primrec fun b : Bool => bif b then Γ'.bit1 else Γ'.bit0 := Primrec.dom_finite _
  have hc : Primrec fun p : ℕ × List Γ' => p.1 == 0 :=
    Primrec.beq.comp Primrec.fst (Primrec.const 0)
  have hr : Primrec fun p : ℕ × List Γ' =>
      (p.1.div2, p.2 ++ [bif p.1.bodd then Γ'.bit1 else Γ'.bit0]) :=
    (Primrec.nat_div2.comp Primrec.fst).pair
      (Primrec.list_append.comp Primrec.snd
        (Primrec.list_cons.comp (hdig.comp (Primrec.nat_bodd.comp Primrec.fst))
          (Primrec.const [])))
  exact (Primrec.cond hc Primrec.id hr).of_eq fun p => rfl

/-- The binary numeral `trNat` is primitive recursive. -/
theorem primrec_trNat : Primrec trNat :=
  (Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
    (primrec_bstep.comp Primrec.snd).to₂)).of_eq fun n => (trNat_eq_iterate n).symm

/-- The stack word of one number is primitive recursive. -/
theorem primrec_trList_single : Primrec fun n : ℕ => trList [n] :=
  (Primrec.list_append.comp primrec_trNat (Primrec.const [Γ'.cons])).of_eq fun n => by simp

/-- One input cell of `trInit` on the main stack. -/
def mkCell (a : Γ') : Γ1 := (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))

/-- The bottom mark of `trInit`. -/
def markBottom (x : Γ1) : Γ1 := (true, x.2)

/-- `trInit` on the main stack is primitive recursive. -/
theorem primrec_trInit :
    Primrec (TM2to1.trInit (Γ := Γ2) PartrecToTM2.K'.main : List Γ' → List Γ1) := by
  have hL : Primrec fun L : List Γ' => L.reverse.map mkCell :=
    Primrec.list_map Primrec.list_reverse ((Primrec.dom_finite mkCell).comp Primrec.snd).to₂
  exact (Primrec.list_cons.comp ((Primrec.dom_finite markBottom).comp (Primrec.list_headI.comp hL))
    (Primrec.list_tail.comp hL)).of_eq fun L => rfl

/-- The block code of a list is primitive recursive. -/
theorem primrec_blocks : Primrec blocks :=
  Primrec.list_flatMap Primrec.id
    ((Primrec.dom_finite fun a : Γ1 => (benc a).toList).comp Primrec.snd).to₂

/-- The input map is primitive recursive. -/
theorem primrec_inputOf : Primrec inputOf :=
  primrec_blocks.comp (primrec_trInit.comp (primrec_trList_single.comp Primrec.encode))

end InputMap

end Source

/-! ## The source -/

/-- `SourceExists` with a finite control type. -/
def SourceExistsFinite : Prop :=
  ∃ (Q : Type) (_ : DecidableEq Q) (_ : Inhabited Q) (_ : Finite Q) (U : TM0.Machine Bool Q)
    (inputOf : Nat.Partrec.Code → List Bool), Universal U inputOf ∧ ClockComputable U inputOf

/-- `SourceExistsFinite` as stated: the reification of `Source.M0` over `Fin n`, with the
input map `Source.inputOf`. -/
theorem sourceExistsFinite : SourceExistsFinite := by
  obtain ⟨n, inst, U, hU⟩ := reify Source.M0 Source.S0 Source.supports0
  refine ⟨Fin n, inferInstance, inst, inferInstance, U, Source.inputOf, fun c => ?_, ?_⟩
  · exact (Source.universal_M0 c).trans (exists_congr fun t => hU _ t)
  · exact clockComputable_of U Source.primrec_inputOf.to_comp

/-- `SourceExists` as stated. -/
theorem sourceExists : SourceExists := by
  obtain ⟨Q, i₁, i₂, -, U, f, hU, hC⟩ := sourceExistsFinite
  exact ⟨Q, i₁, i₂, U, f, hU, hC⟩

/-- `SourceExistsFinite` in primitive recursive form. The control is `Fin n`, with the start
control as its `Inhabited` instance; the input map is primitive recursive; and the clock
`haltedBy` is primitive recursive in the code and the bound. It strengthens
`SourceExistsFinite`, and so `SourceExists`, at two points: `Fin n` is a named finite control,
and `Primrec₂` implies `Computable₂`, which is `ClockComputable`
(`sourceExistsFinite_of_primrec`). Thus the clock of the source is primitive recursive, not
only computable. -/
def SourceExistsPrimrec : Prop :=
  ∃ (n : ℕ) (_ : Inhabited (Fin n)) (U : TM0.Machine Bool (Fin n))
    (inputOf : Nat.Partrec.Code → List Bool), Primrec inputOf ∧ Universal U inputOf ∧
      Primrec₂ fun (c : Nat.Partrec.Code) (k : ℕ) => haltedBy U (inputOf c) k

/-- `SourceExistsPrimrec` as stated: the reification of `Source.M0` over `Fin n`, with the
input map `Source.inputOf`. The clock is `primrec_haltedBy` composed with
`Source.primrec_inputOf`. -/
theorem sourceExistsPrimrec : SourceExistsPrimrec := by
  obtain ⟨n, inst, U, hU⟩ := reify Source.M0 Source.S0 Source.supports0
  refine ⟨n, inst, U, Source.inputOf, Source.primrec_inputOf, fun c => ?_, ?_⟩
  · exact (Source.universal_M0 c).trans (exists_congr fun t => hU _ t)
  · exact (primrec_haltedBy U).comp (Source.primrec_inputOf.comp Primrec.fst) Primrec.snd

/-- The primitive recursive form gives `SourceExistsFinite`: `Fin n` is finite, and a
primitive recursive clock is computable. -/
theorem sourceExistsFinite_of_primrec (h : SourceExistsPrimrec) : SourceExistsFinite := by
  obtain ⟨n, inst, U, f, -, hU, hC⟩ := h
  exact ⟨Fin n, inferInstance, inst, inferInstance, U, f, hU, hC.to_comp⟩

/-- Theorem N with content: one source over `Bool` with a finite control type satisfies
`Universal` and `ClockComputable`, its hard family has no computable memory cutoff, and each
instance of the family is in the fragment `HardShape` with the bound 1. -/
theorem theoremN_content :
    ∃ (Q : Type) (_ : DecidableEq Q) (_ : Inhabited Q) (_ : Finite Q) (U : TM0.Machine Bool Q)
      (inputOf : Nat.Partrec.Code → List Bool),
      Universal U inputOf ∧ ClockComputable U inputOf ∧
        NoComputableCutoff (hard U inputOf) ∧ ∀ c, HardShape (hard U inputOf c) 1 := by
  obtain ⟨Q, i₁, i₂, i₃, U, f, hU, hC⟩ := sourceExistsFinite
  exact ⟨Q, i₁, i₂, i₃, U, f, hU, hC, theoremN Q U f hU hC, fun c => hardOf_hardShape U (f c)⟩

end Minerva.Transition.Adapter.Hard

/-- info: 'Minerva.Transition.Adapter.Hard.reify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reify

/-- info: 'Minerva.Transition.Adapter.Hard.Source.fintypeK'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.fintypeK'

/-- info: 'Minerva.Transition.Adapter.Hard.Source.exists_univ_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.exists_univ_code

/-- info: 'Minerva.Transition.Adapter.Hard.Source.univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.univ

/-- info: 'Minerva.Transition.Adapter.Hard.Source.univ_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.univ_eval

/-- info: 'Minerva.Transition.Adapter.Hard.Source.univ_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.univ_dom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Λ2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Λ2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.instInhabitedΛ2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.instInhabitedΛ2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.σ2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.σ2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Γ2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Γ2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.M2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.M2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.tm2_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.tm2_init

/-- info: 'Minerva.Transition.Adapter.Hard.Source.tm2_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.tm2_dom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Γ1' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Γ1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Λ1' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Λ1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.M1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.M1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.tm1_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.tm1_dom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.exists_bool_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.exists_bool_code

/-- info: 'Minerva.Transition.Adapter.Hard.Source.bw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.bw

/-- info: 'Minerva.Transition.Adapter.Hard.Source.benc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.benc

/-- info: 'Minerva.Transition.Adapter.Hard.Source.bdec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.bdec

/-- info: 'Minerva.Transition.Adapter.Hard.Source.benc0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.benc0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.bencdec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.bencdec

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Λ1b' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Λ1b

/-- info: 'Minerva.Transition.Adapter.Hard.Source.M1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.M1b

/-- info: 'Minerva.Transition.Adapter.Hard.Source.blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.blocks

/-- info: 'Minerva.Transition.Adapter.Hard.Source.trCfg_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.trCfg_init

/-- info: 'Minerva.Transition.Adapter.Hard.Source.tm1to1_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.tm1to1_dom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.Λ0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.Λ0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.M0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.M0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.tm0_dom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.tm0_dom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.inputOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.inputOf

/-- info: 'Minerva.Transition.Adapter.Hard.Source.universal_M0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.universal_M0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.supports2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.supports2

/-- info: 'Minerva.Transition.Adapter.Hard.Source.S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.S1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.supports1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.supports1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.S1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.S1b

/-- info: 'Minerva.Transition.Adapter.Hard.Source.supports1b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.supports1b

/-- info: 'Minerva.Transition.Adapter.Hard.Source.S0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.S0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.supports0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.supports0

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primcodableΓ'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primcodableΓ'

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primcodableΓ1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primcodableΓ1

/-- info: 'Minerva.Transition.Adapter.Hard.Source.bstep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.bstep

/-- info: 'Minerva.Transition.Adapter.Hard.Source.num_ofNat'_ne_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.num_ofNat'_ne_zero

/-- info: 'Minerva.Transition.Adapter.Hard.Source.trNat_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.trNat_bit

/-- info: 'Minerva.Transition.Adapter.Hard.Source.bstep_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.bstep_iterate

/-- info: 'Minerva.Transition.Adapter.Hard.Source.trNat_eq_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.trNat_eq_iterate

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_bstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_bstep

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_trNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_trNat

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_trList_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_trList_single

/-- info: 'Minerva.Transition.Adapter.Hard.Source.mkCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.mkCell

/-- info: 'Minerva.Transition.Adapter.Hard.Source.markBottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.markBottom

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_trInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_trInit

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_blocks

/-- info: 'Minerva.Transition.Adapter.Hard.Source.primrec_inputOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.Source.primrec_inputOf

/-- info: 'Minerva.Transition.Adapter.Hard.SourceExistsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.SourceExistsFinite

/-- info: 'Minerva.Transition.Adapter.Hard.sourceExistsFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.sourceExistsFinite

/-- info: 'Minerva.Transition.Adapter.Hard.sourceExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.sourceExists

/-- info: 'Minerva.Transition.Adapter.Hard.SourceExistsPrimrec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.SourceExistsPrimrec

/-- info: 'Minerva.Transition.Adapter.Hard.sourceExistsPrimrec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.sourceExistsPrimrec

/-- info: 'Minerva.Transition.Adapter.Hard.sourceExistsFinite_of_primrec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.sourceExistsFinite_of_primrec

/-- info: 'Minerva.Transition.Adapter.Hard.theoremN_content' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.theoremN_content
