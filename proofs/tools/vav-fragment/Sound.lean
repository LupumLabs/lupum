import Fragment

/-!
# Soundness (T4, first half) and the chain bridge

Invariants, stated before the proofs:
* every successful call returns a suffix `r` of its input, `ts = c ++ r`, and the
  consumed `c` derives the returned tree;
* `chains` from state (`dis`, `con`) consumes a flat sequence of `op Unary`
  (`Cont`), and a unary followed by `Cont` from `([], [e0])` derives `DExpr`
  (`Cont.expr`; the converse is `or_cont` in `Complete.lean`);
* `expression` and `chains` stop only before a token that is not `&&` or `||`.
-/

namespace VavFragment

/-- The next two tokens are `&&` or `||` as `eat_joint` reads them. -/
def opAhead : List Tok → Bool
  | .punct .amp true :: .punct .amp _ :: _ => true
  | .punct .pipe true :: .punct .pipe _ :: _ => true
  | _ => false

section Cont
variable (M : Nat)

/-- What `chains` consumes from state (`dis`, `con`): a flat run of `op Unary`, and the
tree it builds. -/
inductive Cont : Nat → List Tok → List Expr → List Expr → Expr → Prop
  | stop {d dis con} : Cont d [] dis con (chain .or (dis ++ [chain .and con]))
  | and {d u e c dis con r} (s : Bool) : DUnary M d u e → Cont d c dis (con ++ [e]) r →
      Cont d (andOp s ++ u ++ c) dis con r
  | or {d u e c dis con r} (s : Bool) : DUnary M d u e →
      Cont d c (dis ++ [chain .and con]) [e] r → Cont d (orOp s ++ u ++ c) dis con r

end Cont

variable {M : Nat}

/-! ## Lists and tokens -/

theorem bangs_spec : ∀ ts : List Tok,
    ∃ ss, ts = bangOps ss ++ (bangs ts).2 ∧ ss.length = (bangs ts).1
  | .punct .bang j :: ts => by
    obtain ⟨ss, h1, h2⟩ := bangs_spec ts
    exact ⟨j :: ss, by simp [bangs, bangOps] at h1 ⊢; exact h1, by simp [bangs, h2]⟩
  | [] => ⟨[], rfl, rfl⟩
  | .punct .amp _ :: _ | .punct .pipe _ :: _ | .punct .hash _ :: _ | .punct .colon _ :: _
  | .punct .comma _ :: _ | .punct .minus _ :: _ | .punct .gt _ :: _ | .punct .eq _ :: _
  | .punct .other _ :: _ | .ident _ :: _ | .lit _ :: _ | .group _ _ :: _ => ⟨[], rfl, rfl⟩

/-- Does not begin with `!`. -/
def noBang : List Tok → Bool
  | .punct .bang _ :: _ => false
  | _ => true

theorem bangs_app (ss : List Bool) (ts : List Tok) (h : noBang ts = true) :
    bangs (bangOps ss ++ ts) = (ss.length, ts) := by
  induction ss with
  | nil =>
    match ts, h with
    | [], _ => rfl
    | .punct .bang _ :: _, h => simp [noBang] at h
    | .punct .amp _ :: _, _ | .punct .pipe _ :: _, _ | .punct .hash _ :: _, _
    | .punct .colon _ :: _, _ | .punct .comma _ :: _, _ | .punct .minus _ :: _, _
    | .punct .gt _ :: _, _ | .punct .eq _ :: _, _ | .punct .other _ :: _, _
    | .ident _ :: _, _ | .lit _ :: _, _ | .group _ _ :: _, _ => rfl
  | cons s ss ih => simp [bangOps] at ih ⊢; simp [bangs, ih]

theorem bangs_noBang : ∀ ts : List Tok, noBang (bangs ts).2 = true
  | .punct .bang _ :: ts => by simp only [bangs]; exact bangs_noBang ts
  | [] => rfl
  | .punct .amp _ :: _ | .punct .pipe _ :: _ | .punct .hash _ :: _ | .punct .colon _ :: _
  | .punct .comma _ :: _ | .punct .minus _ :: _ | .punct .gt _ :: _ | .punct .eq _ :: _
  | .punct .other _ :: _ | .ident _ :: _ | .lit _ :: _ | .group _ _ :: _ => rfl

theorem unwrap_brace : ∀ (t : Tok) (g : List Tok), unwrap [t] = [.group .brace g] →
    ∀ d e, DTail M d g e → DHBlock M d t e
  | .group .brace g', g, h, d, e, ht => by
    simp [unwrap] at h; subst h; exact .brace ht
  | .group .none [t'], g, h, d, e, ht => by
    simp only [unwrap] at h; exact .none (unwrap_brace t' g h d e ht)
  | .group .none [], g, h, _, _, _ => by simp [unwrap] at h
  | .group .none (_ :: _ :: _), g, h, _, _, _ => by simp [unwrap] at h
  | .group .paren _, _, h, _, _, _ | .group .bracket _, _, h, _, _, _ => by simp [unwrap] at h
  | .ident _, _, h, _, _, _ | .punct _ _, _, h, _, _, _ | .lit _, _, h, _, _, _ => by
    simp [unwrap] at h

theorem hidden_brace {ts g rest : List Tok} (h : hidden .brace ts = some (g, rest)) :
    ∃ t, ts = t :: rest ∧ unwrap [t] = [.group .brace g] := by
  match ts with
  | [] => simp [hidden] at h
  | t :: ts' =>
    simp only [hidden] at h
    split at h
    · rename_i δ g' hu
      split at h
      · rename_i hδ; simp at h; obtain ⟨rfl, rfl⟩ := h; subst hδ; exact ⟨t, rfl, hu⟩
      · simp at h
    · simp at h

/-! ## Chains: `lead` and the bridge from `Cont` to `DExpr` -/

theorem lead_chain_or (x : Expr) (xs : List Expr) : lead (chain .or (x :: xs)) = lead x := by
  cases xs <;> simp [chain, lead]

theorem lead_chain_and (x : Expr) (xs : List Expr) : lead (chain .and (x :: xs)) = lead x := by
  cases xs <;> simp [chain, lead]

/-- The lead of a chain state: the first operand of `dis ++ [chain .and con]`. -/
def stateLead (dis con : List Expr) : Expr := lead (chain .or (dis ++ [chain .and con]))

theorem stateLead_and (dis con : List Expr) (u : Expr) (hc : con ≠ []) :
    stateLead dis (con ++ [u]) = stateLead dis con := by
  unfold stateLead
  match dis, con, hc with
  | [], c :: cs, _ => simp [lead_chain_or, lead_chain_and]
  | x :: xs, _, _ => simp [lead_chain_or]

theorem stateLead_or (dis con : List Expr) (u : Expr) (hc : con ≠ []) :
    stateLead (dis ++ [chain .and con]) [u] = stateLead dis con := by
  unfold stateLead
  match dis, con, hc with
  | [], c :: cs, _ => simp [lead_chain_or, lead_chain_and]
  | x :: xs, _, _ => simp [lead_chain_or]

theorem Cont.lead_eq {d c dis con e} (h : Cont M d c dis con e) (hc : con ≠ []) :
    lead e = stateLead dis con := by
  induction h with
  | stop => rfl
  | and s _ _ ih => rw [ih (by simp), stateLead_and _ _ _ hc]
  | or s _ _ ih => rw [ih (by simp), stateLead_or _ _ _ hc]

theorem Cont.lead_single {d c e} {a : Expr} (h : Cont M d c [] [a] e) : lead e = lead a := by
  rw [h.lead_eq (by simp)]; simp [stateLead, chain]

theorem DConj.snoc {d pc con} {u e} (hu : DUnary M d u e) (s : Bool) :
    DConj M d pc con → DConj M d (pc ++ andOp s ++ u) (con ++ [e])
  | .one h1 => by simpa using DConj.cons s h1 (.one hu)
  | .cons s' h1 h2 => by simpa [List.append_assoc] using DConj.cons s' h1 (DConj.snoc hu s h2)

theorem Cont.toExpr {d c dis con e} (h : Cont M d c dis con e) :
    ∀ pd ess0 pc, (∀ ts ess, DOr M d ts ess → DOr M d (pd ++ ts) (ess0 ++ ess)) →
      dis = ess0.map (chain .and) → DConj M d pc con → DExpr M d (pd ++ pc ++ c) e := by
  induction h with
  | stop =>
    intro pd ess0 pc hpd hdis hpc
    have := hpd _ _ (DOr.one hpc)
    have hx := DExpr.mk this
    simpa [hdis, List.map_append] using hx
  | and s hu _ ih =>
    intro pd ess0 pc hpd hdis hpc
    have := ih pd ess0 _ hpd hdis (DConj.snoc hu s hpc)
    simpa [List.append_assoc] using this
  | or s hu _ ih =>
    rename_i u _ _ _ con _ _
    intro pd ess0 pc hpd hdis hpc
    have := ih (pd ++ pc ++ orOp s) (ess0 ++ [con]) u
      (fun ts ess h => by simpa [List.append_assoc] using hpd _ _ (DOr.cons s hpc h))
      (by simp [hdis]) (.one hu)
    simpa [List.append_assoc] using this

theorem Cont.expr {d u0 e0 c e} (hu : DUnary M d u0 e0) (h : Cont M d c [] [e0] e) :
    DExpr M d (u0 ++ c) e := by
  simpa using h.toExpr [] [] u0 (fun ts ess h => by simpa using h) rfl (.one hu)

theorem nested_ok {M d d' : Nat} {t : Tok} (h : nested M d t = .ok d') : d + 1 < M ∧ d' = d + 1 := by
  unfold nested at h; split at h
  · simp at h; exact ⟨by assumption, h.symm⟩
  · simp at h

theorem isWord_if {ts : List Tok} (h : isWord wIf ts = true) : ∃ r, ts = .ident wIf :: r := by
  match ts with
  | .ident w :: r => simp [isWord] at h; subst h; exact ⟨r, rfl⟩
  | [] | .punct _ _ :: _ | .lit _ :: _ | .group _ _ :: _ => simp [isWord] at h

theorem leadsSpec_other {ts : List Tok} {x : Expr}
    (h1 : ∀ w tl, ts = .ident w :: tl → False) (h2 : ∀ g tl, ts = .group .brace g :: tl → False)
    (h3 : ∀ g tl, ts = .group .none g :: tl → False) : leadsSpec ts x = false := by
  match ts with
  | [] => rfl
  | .ident w :: tl => exact absurd rfl (h1 w tl)
  | .group .brace g :: tl => exact absurd rfl (h2 g tl)
  | .group .none g :: tl => exact absurd rfl (h3 g tl)
  | .group .paren _ :: _ | .group .bracket _ :: _ | .punct _ _ :: _ | .lit _ :: _ => rfl

theorem DExpr.single {d c a} (h : DAtom M d c a) : DExpr M d c a := by
  simpa [chain] using DExpr.mk (DOr.one (DConj.one (DUnary.atom h)))

theorem DAtom.head_none {d c a rest g tl} (h : DAtom M d c a)
    (he : c ++ rest = .group .none g :: tl) : c = [.group .none g] ∧ rest = tl ∧ ∃ x, a = .group x := by
  cases h <;> simp_all

/-! ## Soundness of each function, by induction on fuel -/

section
variable {L : List Tok → Expr → Bool}

/-- What each function's success means. -/
def SoundAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ d ts e r, block L M n d ts = .ok (e, r) → ∃ t, ts = t :: r ∧ DHBlock M d t e) ∧
  (∀ d ts e, tail L M n d ts = .ok (e, []) → DTail M d ts e) ∧
  (∀ d ts e r, expression L M n d ts = .ok (e, r) →
    ∃ c, ts = c ++ r ∧ DExpr M d c e ∧ opAhead r = false) ∧
  (∀ d dis con ts e r, chains L M n d dis con ts = .ok (e, r) →
    ∃ c, ts = c ++ r ∧ Cont M d c dis con e ∧ opAhead r = false) ∧
  (∀ d ts e r, unary L M n d ts = .ok (e, r) → ∃ c, ts = c ++ r ∧ DUnary M d c e) ∧
  (∀ d ts e r, atom L M n d ts = .ok (e, r) → ∃ c, ts = c ++ r ∧ DAtom M d c e) ∧
  (∀ d ts e r, conditional L M n d (.ident wIf :: ts) = .ok (e, r) →
    ∃ c, ts = c ++ r ∧ DAtom M d (.ident wIf :: c) e) ∧
  (∀ d acc x ts e r, clauses L M n d acc (x :: ts) = .ok (e, r) →
    ∃ c cs o, ts = c ++ r ∧ DIf M d c cs o ∧ e = .ite (acc ++ cs) o)

theorem soundAt (hL : ∀ g a, L g a = false → leadsN g a = false) : ∀ n, SoundAt L M n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [block, tail, expression,
      chains, unary, atom, conditional, clauses]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- block
      intro d ts e r h
      simp only [block] at h
      split at h
      · simp at h
      · rename_i g rest hh
        obtain ⟨t, rfl, hu⟩ := hidden_brace hh
        split at h
        · rename_i e' ht; simp at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨t, rfl, unwrap_brace t g hu d e' (iT d g e' ht)⟩
        · simp at h
        · simp at h
    · -- tail
      intro d ts e h
      rw [tail.eq_def] at h; dsimp only at h
      split at h
      · rename_i w tl
        split at h
        · rename_i hw; subst hw
          obtain ⟨c, hc, ha⟩ := iI d tl e [] h
          simp at hc; subst hc
          exact .exc ha (by simp [leadsSpec])
        · rename_i hw
          obtain ⟨c, hc, he, _⟩ := iE d _ e [] h
          simp at hc; subst hc
          exact .expr he (by simp [leadsSpec, hw])
      · obtain ⟨c, hc, ha⟩ := iA d _ e [] h
        simp at hc; subst hc
        exact .exc ha (by simp [leadsSpec])
      · rename_i g tl
        split at h
        · rename_i a rest ha
          obtain ⟨c, hc, hda⟩ := iA d _ a rest ha
          obtain ⟨rfl, rfl, x, rfl⟩ := DAtom.head_none hda hc.symm
          split at h
          · simp at h; obtain ⟨rfl, rfl⟩ := h
            cases hN : leadsN g (.group x)
            · exact .expr (DExpr.single hda) (by simp [leadsSpec, chain, lead, hN])
            · exact .exc hda (by simp [leadsSpec, hN])
          · rename_i hLa
            obtain ⟨c', hc', hcont, _⟩ := iC d [] [.group x] rest e [] h
            simp at hc'; subst hc'
            have hl := hcont.lead_single
            exact .expr (Cont.expr (.atom hda) hcont)
              (by simp [leadsSpec, hl, lead, hL g _ (by simpa using hLa)])
        · simp at h
      · rename_i h1 h2 h3
        obtain ⟨c, hc, he, -⟩ := iE d _ e [] h
        rw [List.append_nil] at hc; subst hc
        exact .expr he (leadsSpec_other h1 h2 h3)
    · -- expression
      intro d ts e r h
      simp only [expression] at h
      split at h
      · rename_i u rest hu
        obtain ⟨c1, rfl, hd⟩ := iU d ts u rest hu
        obtain ⟨c2, rfl, hc, hop⟩ := iC d [] [u] rest e r h
        exact ⟨c1 ++ c2, by simp, Cont.expr hd hc, hop⟩
      · simp at h
    · -- chains
      intro d dis con ts e r h
      rw [chains.eq_def] at h; dsimp only at h
      split at h
      · rename_i s rest
        split at h
        · rename_i u rest' hu
          obtain ⟨c1, rfl, hd⟩ := iU d rest u rest' hu
          obtain ⟨c2, rfl, hc, hop⟩ := iC d dis (con ++ [u]) rest' e r h
          exact ⟨andOp s ++ c1 ++ c2, by simp [andOp], Cont.and s hd hc, hop⟩
        · simp at h
      · rename_i s rest
        split at h
        · rename_i u rest' hu
          obtain ⟨c1, rfl, hd⟩ := iU d rest u rest' hu
          obtain ⟨c2, rfl, hc, hop⟩ := iC d (dis ++ [chain .and con]) [u] rest' e r h
          exact ⟨orOp s ++ c1 ++ c2, by simp [orOp], Cont.or s hd hc, hop⟩
        · simp at h
      · rename_i h1 h2
        simp at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], by simp, .stop, ?_⟩
        unfold opAhead
        split
        · exact absurd rfl (h1 _ _)
        · exact absurd rfl (h2 _ _)
        · rfl
    · -- unary
      intro d ts e r h
      simp only [unary] at h
      split at h
      · rename_i a rest ha
        simp at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨c, hc, hd⟩ := iA d _ a rest ha
        obtain ⟨ss, hss, hlen⟩ := bangs_spec ts
        refine ⟨bangOps ss ++ c, by rw [hss, hc]; simp, ?_⟩
        split
        · rename_i h0
          have : ss = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst this; simpa [bangOps] using DUnary.atom hd
        · rename_i h0
          rw [← hlen]
          exact DUnary.not (by intro h'; subst h'; simp at hlen; omega) hd
      · simp at h
    · -- atom
      intro d ts e r h
      rw [atom.eq_def] at h; dsimp only at h
      split at h
      · rename_i w rest
        split at h
        · rename_i hw; subst hw
          obtain ⟨c, rfl, hd⟩ := iI d rest e r h
          exact ⟨.ident wIf :: c, by simp, hd⟩
        · split at h
          · rename_i hw'; subst hw'; simp at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨[.ident wTrue], by simp, .tt⟩
          · split at h
            · rename_i hw'; subst hw'; simp at h; obtain ⟨rfl, rfl⟩ := h
              exact ⟨[.ident wFalse], by simp, .ff⟩
            · split at h
              · simp at h
              · rename_i hres; simp at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨[.ident w], by simp, .name (by simpa using hres)⟩
      · rename_i δ g rest
        split at h
        · split at h
          · simp at h
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            split at h
            · rename_i e' he; simp at h; obtain ⟨rfl, rfl⟩ := h
              obtain ⟨c, hc, hd, _⟩ := iE (d + 1) g e' [] he
              simp at hc; subst hc
              exact ⟨[.group .paren g], by simp, .paren hlt hd⟩
            · simp at h
            · simp at h
        · split at h
          · simp at h
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            split at h
            · rename_i e' he; simp at h; obtain ⟨rfl, rfl⟩ := h
              obtain ⟨c, hc, hd, _⟩ := iE (d + 1) g e' [] he
              simp at hc; subst hc
              exact ⟨[.group .none g], by simp, .none hlt hd⟩
            · simp at h
            · simp at h
        · split at h
          · simp at h
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            split at h
            · rename_i e' rest' he; simp at h; obtain ⟨rfl, rfl⟩ := h
              obtain ⟨t, ht, hb⟩ := iB (d + 1) _ e' rest' he
              simp at ht; obtain ⟨rfl, rfl⟩ := ht
              cases hb with
              | brace hb => exact ⟨[.group .brace g], by simp, .block hlt hb⟩
            · simp at h
        · simp at h
      · simp at h
    · -- conditional
      intro d ts e r h
      simp only [conditional] at h
      split at h
      · simp at h
      · rename_i d' hn
        obtain ⟨hlt, rfl⟩ := nested_ok hn
        obtain ⟨c, cs, o, hc, hd, rfl⟩ := iCl (d + 1) [] (.ident wIf) ts e r h
        exact ⟨c, hc, by simpa using DAtom.ite hlt hd⟩
    · -- clauses
      intro d acc x ts e r h
      simp only [clauses, List.tail_cons] at h
      split at h
      · simp at h
      · rename_i c1 r1 hc1
        obtain ⟨c, rfl, hdc, -⟩ := iE d ts c1 r1 hc1
        split at h
        · simp at h
        · rename_i b r2 hb
          obtain ⟨t, rfl, hdb⟩ := iB d r1 b r2 hb
          split at h
          · rename_i w r3
            split at h
            · rename_i hw; subst hw
              split at h
              · rename_i hif
                obtain ⟨r3', rfl⟩ := isWord_if hif
                obtain ⟨c', cs, o, rfl, hdi, rfl⟩ :=
                  iCl d (acc ++ [(c1, b)]) (.ident wIf) r3' e r h
                exact ⟨c ++ t :: .ident wElse :: .ident wIf :: c', (c1, b) :: cs, o,
                  by simp, .more hdc hdb hdi, by simp⟩
              · split at h
                · rename_i o r4 ho; simp at h; obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨t', rfl, hdo⟩ := iB d r3 o r4 ho
                  exact ⟨c ++ t :: .ident wElse :: [t'], [(c1, b)], o, by simp,
                    .last hdc hdb hdo, by simp⟩
                · simp at h
            · simp at h
          · simp at h

end

end VavFragment
