import Complete

/-!
# Headline theorems T1 and T4, and the `leads` divergence

`body L M ts` is `block` at level 0 then `finish`, with fuel `8 * size ts + 8`.
`leadsN` is the grammar's reading of `Expr::leads`, which the current Rust implements;
`leadsAll` is the reading of earlier versions.
-/

namespace VavFragment

variable {M : Nat}

/-! ## Readings of `leads` -/

theorem strip_leads (k : Nat) : ∀ a : Expr,
    isIfOrBlock (strip k a) = true → isIfOrBlock (stripAll a) = true := by
  induction k with
  | zero => intro a h; cases a <;> simp_all [strip, stripAll, isIfOrBlock]
  | succ k ih =>
    intro a h
    cases a with
    | group a => simp only [strip, stripAll] at h ⊢; exact ih a h
    | _ => simp_all [strip, stripAll, isIfOrBlock]

/-- `leadsAll` refuses every tail that `leadsN` refuses as one atom. -/
theorem leadsAll_ge (g : List Tok) (a : Expr) : leadsAll g a = false → leadsN g a = false := by
  intro h
  cases hN : leadsN g a
  · rfl
  · have := strip_leads _ _ hN; simp [leadsAll] at h; rw [this] at h; cases h

theorem leadsN_ge (g : List Tok) (a : Expr) : leadsN g a = false → leadsN g a = false := id

/-! ## T4: soundness, completeness, uniqueness -/

/-- T4 soundness, for either reading of `leads` (any `L` at least `leadsN`). -/
theorem body_sound {L : List Tok → Expr → Bool} (hL : ∀ g a, L g a = false → leadsN g a = false)
    {ts : List Tok} {e : Expr} (h : body L M ts = .ok e) : DBody M ts e := by
  unfold body bodyF at h
  split at h
  · rename_i e' hb
    simp at h; subst h
    obtain ⟨t, rfl, ht⟩ := (soundAt (M := M) hL _).1 0 ts e' [] hb
    exact ⟨t, rfl, ht⟩
  · simp at h
  · simp at h

/-- T4 completeness, for the grammar's reading. -/
theorem body_complete {ts : List Tok} {e : Expr} (h : DBody M ts e) : body leadsN M ts = .ok e := by
  obtain ⟨t, rfl, ht⟩ := h
  have := (below (M := M) (size [t] + 1)).hblock 0 t e (by omega) ht (fuel [t]) (by simp [fuel]) []
  simp [body, bodyF, this]

/-! ## The grammar is monotone in the bound -/

section Mono
variable {M M' : Nat}

mutual
theorem DTail.mono (hM : M ≤ M') {d ts e} : DTail M d ts e → DTail M' d ts e
  | .exc ha h => .exc (DAtom.mono hM ha) h
  | .expr he h => .expr (DExpr.mono hM he) h
theorem DExpr.mono (hM : M ≤ M') {d ts e} : DExpr M d ts e → DExpr M' d ts e
  | .mk ho => .mk (DOr.mono hM ho)
theorem DOr.mono (hM : M ≤ M') {d ts ess} : DOr M d ts ess → DOr M' d ts ess
  | .one hc => .one (DConj.mono hM hc)
  | .cons s hc ho => .cons s (DConj.mono hM hc) (DOr.mono hM ho)
theorem DConj.mono (hM : M ≤ M') {d ts es} : DConj M d ts es → DConj M' d ts es
  | .one hu => .one (DUnary.mono hM hu)
  | .cons s hu hc => .cons s (DUnary.mono hM hu) (DConj.mono hM hc)
theorem DUnary.mono (hM : M ≤ M') {d ts e} : DUnary M d ts e → DUnary M' d ts e
  | .atom ha => .atom (DAtom.mono hM ha)
  | .not hs ha => .not hs (DAtom.mono hM ha)
theorem DAtom.mono (hM : M ≤ M') {d ts e} : DAtom M d ts e → DAtom M' d ts e
  | .tt => .tt
  | .ff => .ff
  | .name h => .name h
  | .paren hl he => .paren (by omega) (DExpr.mono hM he)
  | .none hl he => .none (by omega) (DExpr.mono hM he)
  | .block hl ht => .block (by omega) (DTail.mono hM ht)
  | .ite hl hi => .ite (by omega) (DIf.mono hM hi)
theorem DIf.mono (hM : M ≤ M') {d ts cs o} : DIf M d ts cs o → DIf M' d ts cs o
  | .last hc ht ht' => .last (DExpr.mono hM hc) (DHBlock.mono hM ht) (DHBlock.mono hM ht')
  | .more hc ht hi => .more (DExpr.mono hM hc) (DHBlock.mono hM ht) (DIf.mono hM hi)
theorem DHBlock.mono (hM : M ≤ M') {d t e} : DHBlock M d t e → DHBlock M' d t e
  | .brace h => .brace (DTail.mono hM h)
  | .none h => .none (DHBlock.mono hM h)
end

theorem DBody.mono (hM : M ≤ M') {ts e} : DBody M ts e → DBody M' ts e
  | ⟨t, h, ht⟩ => ⟨t, h, ht.mono hM⟩

end Mono

/-- T4 uniqueness: at most one tree per stream, whatever the bounds. -/
theorem body_unique {M M' : Nat} {ts : List Tok} {e e' : Expr}
    (h : DBody M ts e) (h' : DBody M' ts e') : e = e' := by
  have a := body_complete (h.mono (Nat.le_max_left M M'))
  have b := body_complete (h'.mono (Nat.le_max_right M M'))
  rw [a] at b; cases b; rfl

/-! ## The divergence of `Expr::leads` from the grammar

`C( N(P(C(x))) || x )`: the tail begins with an invisible group whose stream, with
invisible groups removed, is `P(C(x))`, neither an `If` nor a `Block`, so the
grammar reads `N(..) || x` as one disjunction. `leadsAll` removes the parenthesis
too, takes `N(..)` as the whole tail, and `block` refuses the `||`. -/

def x0 : Tok := .ident (.id 0)

def cexTail : List Tok := [.group .none [.group .paren [.group .brace [x0]]], .punct .pipe true,
  .punct .pipe false, x0]

def cex : List Tok := [.group .brace cexTail]

def cexTree : Expr := .or [.group (.group (.block (.name (.id 0)))), .name (.id 0)]

theorem cex_derivable : DBody 4 cex cexTree := by
  have hx : ∀ d, DAtom 4 d [x0] (.name (.id 0)) := fun _ => .name rfl
  have t3 : DTail 4 3 [x0] (.name (.id 0)) := .expr (DExpr.single (hx 3)) rfl
  have a2 : DAtom 4 2 [.group .brace [x0]] (.block (.name (.id 0))) := .block (by decide) t3
  have a1 : DAtom 4 1 [.group .paren [.group .brace [x0]]] (.group (.block (.name (.id 0)))) :=
    .paren (by decide) (DExpr.single a2)
  have a0 : DAtom 4 0 [.group .none [.group .paren [.group .brace [x0]]]]
      (.group (.group (.block (.name (.id 0))))) := .none (by decide) (DExpr.single a1)
  have ho : DOr 4 0 ([.group .none [.group .paren [.group .brace [x0]]]] ++ orOp false ++ [x0])
      [[.group (.group (.block (.name (.id 0))))], [.name (.id 0)]] :=
    .cons false (.one (.atom a0)) (.one (.one (.atom (hx 0))))
  have he := DExpr.mk ho
  exact ⟨_, rfl, .brace (.expr he (by simp [cexTail, cexTree, leadsSpec, leadsN, nDepth, strip, lead,
    isIfOrBlock]))⟩

theorem cex_grammar_reading : body leadsN 4 cex = .ok cexTree := body_complete cex_derivable

/-- The earlier reading refuses a derivable stream (completeness fails for `leadsAll`). -/
theorem cex_rust_reading : body leadsAll 4 cex = .error .unsupported := by
  simp [body, bodyF, fuel, cex, cexTail, x0, size, block, hidden, unwrap, tail, atom, nested,
    expression, unary, bangs, chains, chain, leadsAll, stripAll, isIfOrBlock, wIf, wTrue, wFalse,
    Word.reserved]

/-- The same at `MAX_DEPTH = 32`. -/
theorem cex_rust_reading_32 : body leadsAll 32 cex = .error .unsupported := by
  simp [body, bodyF, fuel, cex, cexTail, x0, size, block, hidden, unwrap, tail, atom, nested,
    expression, unary, bangs, chains, chain, leadsAll, stripAll, isIfOrBlock, wIf, wTrue, wFalse,
    Word.reserved]
theorem cex_grammar_reading_32 : body leadsN 32 cex = .ok cexTree :=
  body_complete (cex_derivable.mono (by decide))


end VavFragment
