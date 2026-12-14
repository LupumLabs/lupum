import Scan

/-!
# T5: depth refusals are exactly derivation prefixes that need level `M`

`P* M d ts t`: read at level `d`, the stream `ts` begins with a derivation prefix
(completed parts derive under the bound, as `D*`) that ends at the first token `t`
of a production needing level `M`: an `If`, a `P`, `N` or brace atom at level
`M - 1` (`PAtom.lim`). What follows `t` is arbitrary. The rules follow the grammar;
chains are flat (`Unary {op Unary}`), as precedence does not change a prefix.

T5: `body leadsN M ts` refuses for depth at `t` exactly when `PBody M ts t`; with
T4, it never refuses for depth a derivable stream and never accepts a stream that
is not derivable.
-/

namespace VavFragment

/-- A token that begins a production one level down. -/
def nestStart : Tok → Bool
  | .group .paren _ | .group .none _ | .group .brace _ => true
  | .ident w => decide (w = wIf)
  | _ => false

section Prefix
variable (M : Nat)

mutual
inductive PAtom : Nat → List Tok → Tok → Prop
  | lim {d t rest} : M ≤ d + 1 → nestStart t = true → PAtom d (t :: rest) t
  | paren {d g rest t} : d + 1 < M → PExpr (d + 1) g t → PAtom d (.group .paren g :: rest) t
  | none {d g rest t} : d + 1 < M → PExpr (d + 1) g t → PAtom d (.group .none g :: rest) t
  | block {d g rest t} : d + 1 < M → PTail (d + 1) g t → PAtom d (.group .brace g :: rest) t
  | ite {d ts t} : d + 1 < M → PIf (d + 1) ts t → PAtom d (.ident wIf :: ts) t
inductive PUnary : Nat → List Tok → Tok → Prop
  | mk {d ss ts t} : PAtom d ts t → PUnary d (bangOps ss ++ ts) t
/-- After a completed unary inside a chain. -/
inductive PSeq : Nat → List Tok → Tok → Prop
  | andHere {d s ts t} : PUnary d ts t → PSeq d (andOp s ++ ts) t
  | orHere {d s ts t} : PUnary d ts t → PSeq d (orOp s ++ ts) t
  | andMore {d s u e ts t} : DUnary M d u e → PSeq d ts t → PSeq d (andOp s ++ u ++ ts) t
  | orMore {d s u e ts t} : DUnary M d u e → PSeq d ts t → PSeq d (orOp s ++ u ++ ts) t
inductive PExpr : Nat → List Tok → Tok → Prop
  | first {d ts t} : PUnary d ts t → PExpr d ts t
  | more {d u e ts t} : DUnary M d u e → PSeq d ts t → PExpr d (u ++ ts) t
/-- A tail continues past its first unary only if that unary does not lead it. -/
inductive PTail : Nat → List Tok → Tok → Prop
  | first {d ts t} : PUnary d ts t → PTail d ts t
  | more {d u a ts t} : DUnary M d u a → leadsSpec (u ++ ts) a = false → PSeq d ts t →
      PTail d (u ++ ts) t
inductive PHBlock : Nat → Tok → Tok → Prop
  | brace {d g t} : PTail d g t → PHBlock d (.group .brace g) t
  | none {d x t} : PHBlock d x t → PHBlock d (.group .none [x]) t
/-- After the first `if`, at the `If`'s inner level. -/
inductive PIf : Nat → List Tok → Tok → Prop
  | cond {d ts t} : PExpr d ts t → PIf d ts t
  | thn {d c ce x rest t} : DExpr M d c ce → PHBlock d x t → PIf d (c ++ x :: rest) t
  | els {d c ce x te y rest t} : DExpr M d c ce → DHBlock M d x te → PHBlock d y t →
      PIf d (c ++ x :: .ident wElse :: y :: rest) t
  | elif {d c ce x te ts t} : DExpr M d c ce → DHBlock M d x te → PIf d ts t →
      PIf d (c ++ x :: .ident wElse :: .ident wIf :: ts) t
end

/-- The body's stream begins with an `H(Block)` token whose reading needs level `M`. -/
def PBody (ts : List Tok) (t : Tok) : Prop := ∃ x rest, ts = x :: rest ∧ PHBlock M 0 x t

end Prefix

variable {M : Nat}

/-! ## Parser refusal to prefix -/

theorem unwrap_brace_P : ∀ (x : Tok) (g : List Tok), unwrap [x] = [.group .brace g] →
    ∀ d t, PTail M d g t → PHBlock M d x t
  | .group .brace g', g, h, d, t, ht => by simp [unwrap] at h; subst h; exact .brace ht
  | .group .none [x'], g, h, d, t, ht => by
    simp only [unwrap] at h; exact .none (unwrap_brace_P x' g h d t ht)
  | .group .none [], g, h, _, _, _ => by simp [unwrap] at h
  | .group .none (_ :: _ :: _), g, h, _, _, _ => by simp [unwrap] at h
  | .group .paren _, _, h, _, _, _ | .group .bracket _, _, h, _, _, _ => by simp [unwrap] at h
  | .ident _, _, h, _, _, _ | .punct _ _, _, h, _, _, _ | .lit _, _, h, _, _, _ => by
    simp [unwrap] at h

theorem PExpr.toTail {d ts t} (h : PExpr M d ts t) (hl : ∀ a, leadsSpec ts a = false) :
    PTail M d ts t := by
  cases h with
  | first h => exact .first h
  | more hu hs => exact .more hu (hl _) hs

theorem nested_err' {M d : Nat} {t : Tok} {k : Err} (h : nested M d t = .error k) :
    k = .depth t ∧ M ≤ d + 1 := by
  unfold nested at h; split at h
  · simp at h
  · simp at h; exact ⟨h.symm, by omega⟩

def ToPrefixAt (M n : Nat) : Prop :=
  (∀ d ts t, block leadsN M n d ts = .error (.depth t) → ∃ x rest, ts = x :: rest ∧ PHBlock M d x t) ∧
  (∀ d ts t, tail leadsN M n d ts = .error (.depth t) → PTail M d ts t) ∧
  (∀ d ts t, expression leadsN M n d ts = .error (.depth t) → PExpr M d ts t) ∧
  (∀ d dis con ts t, chains leadsN M n d dis con ts = .error (.depth t) → PSeq M d ts t) ∧
  (∀ d ts t, unary leadsN M n d ts = .error (.depth t) → PUnary M d ts t) ∧
  (∀ d ts t, atom leadsN M n d ts = .error (.depth t) → PAtom M d ts t) ∧
  (∀ d ts t, conditional leadsN M n d (.ident wIf :: ts) = .error (.depth t) →
    PAtom M d (.ident wIf :: ts) t) ∧
  (∀ d acc x ts t, clauses leadsN M n d acc (x :: ts) = .error (.depth t) → PIf M d ts t)

theorem toPrefixAt : ∀ n, ToPrefixAt M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [block, tail,
      expression, chains, unary, atom, conditional, clauses]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    obtain ⟨sB, _, sE, _, sU, sA, _, _⟩ := soundAt (M := M) leadsN_ge n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d ts t h
      simp only [block] at h
      split at h
      · simp at h
      · rename_i g rest hh
        obtain ⟨x, rfl, hu⟩ := hidden_brace hh
        split at h
        · simp at h
        · simp at h
        · rename_i k hk; simp at h; subst h
          exact ⟨x, rest, rfl, unwrap_brace_P x g hu d t (iT d g t hk)⟩
    · intro d ts t h
      rw [tail.eq_def] at h; dsimp only at h
      split at h
      · rename_i w tl
        split at h
        · rename_i hw; subst hw
          exact .first (by simpa [bangOps] using PUnary.mk (M := M) (ss := []) (iI d tl t h))
        · rename_i hw
          exact (iE d _ t h).toTail (fun a => by simp [leadsSpec, hw])
      · exact .first (by simpa [bangOps] using PUnary.mk (M := M) (ss := []) (iA d _ t h))
      · rename_i g tl
        split at h
        · rename_i a rest ha
          split at h
          · simp at h
          · rename_i hLa
            obtain ⟨c, hc, hda⟩ := sA d _ a rest ha
            obtain ⟨hc1, rfl, x, rfl⟩ := DAtom.head_none hda hc.symm
            subst hc1
            have := iC d [] [.group x] _ t h
            exact .more (.atom hda) (by simpa [leadsSpec] using hLa) this
        · rename_i k hk; simp at h; subst h
          exact .first (by simpa [bangOps] using PUnary.mk (M := M) (ss := []) (iA d _ t hk))
      · rename_i h1 h2 h3
        exact (iE d _ t h).toTail (fun a => leadsSpec_other h1 h2 h3)
    · intro d ts t h
      simp only [expression] at h
      split at h
      · rename_i u rest hu
        obtain ⟨c, rfl, hd⟩ := sU d _ u rest hu
        exact .more hd (iC d [] [u] rest t h)
      · rename_i k hk; simp at h; subst h; exact .first (iU d ts t hk)
    · intro d dis con ts t h
      rw [chains.eq_def] at h; dsimp only at h
      split at h
      · rename_i s rest
        split at h
        · rename_i u rest' hu
          obtain ⟨c, rfl, hd⟩ := sU d _ u rest' hu
          have := PSeq.andMore (s := s) hd (iC d _ _ rest' t h)
          simpa [andOp] using this
        · rename_i k hk; simp at h; subst h
          simpa [andOp] using PSeq.andHere (M := M) (s := s) (iU d rest t hk)
      · rename_i s rest
        split at h
        · rename_i u rest' hu
          obtain ⟨c, rfl, hd⟩ := sU d _ u rest' hu
          have := PSeq.orMore (s := s) hd (iC d _ _ rest' t h)
          simpa [orOp] using this
        · rename_i k hk; simp at h; subst h
          simpa [orOp] using PSeq.orHere (M := M) (s := s) (iU d rest t hk)
      · simp at h
    · intro d ts t h
      simp only [unary] at h
      obtain ⟨ss, hs, _⟩ := bangs_spec ts
      split at h
      · simp at h
      · rename_i k hk; simp at h; subst h
        rw [hs]; exact .mk (iA d _ t hk)
    · intro d ts t h
      rw [atom.eq_def] at h; dsimp only at h
      split at h
      · rename_i w rest
        split at h
        · rename_i hw; subst hw; exact iI d rest t h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h <;> simp at h
      · rename_i δ g rest
        split at h
        · split at h
          · rename_i k hk; simp at h; subst h
            obtain ⟨he, hM⟩ := nested_err' hk
            cases he; exact .lim hM rfl
          · rename_i d' hd
            obtain ⟨hlt, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              exact .paren hlt (iE (d + 1) g t hk)
        · split at h
          · rename_i k hk; simp at h; subst h
            obtain ⟨he, hM⟩ := nested_err' hk
            cases he; exact .lim hM rfl
          · rename_i d' hd
            obtain ⟨hlt, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              exact .none hlt (iE (d + 1) g t hk)
        · split at h
          · rename_i k hk; simp at h; subst h
            obtain ⟨he, hM⟩ := nested_err' hk
            cases he; exact .lim hM rfl
          · rename_i d' hd
            obtain ⟨hlt, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              obtain ⟨x, rest', hx, hb⟩ := iB (d + 1) _ t hk
              simp at hx; obtain ⟨rfl, rfl⟩ := hx
              cases hb with
              | brace hb => exact .block hlt hb
        · simp at h
      · simp at h
    · intro d ts t h
      simp only [conditional, List.headD_cons] at h
      split at h
      · rename_i k hk; simp at h; subst h
        obtain ⟨he, hM⟩ := nested_err' hk
        cases he; exact .lim hM (by simp [nestStart])
      · rename_i d' hd
        obtain ⟨hlt, rfl⟩ := nested_ok hd
        exact .ite hlt (iCl (d + 1) [] (.ident wIf) ts t h)
    · intro d acc x ts t h
      simp only [clauses, List.tail_cons] at h
      split at h
      · rename_i k hk; simp at h; subst h; exact .cond (iE d ts t hk)
      · rename_i c1 r1 hc1
        obtain ⟨c, rfl, hdc, -⟩ := sE d ts c1 r1 hc1
        split at h
        · rename_i k hk; simp at h; subst h
          obtain ⟨y, rest, rfl, hb⟩ := iB d r1 t hk
          exact .thn hdc hb
        · rename_i b r2 hb
          obtain ⟨y, rfl, hdb⟩ := sB d r1 b r2 hb
          split at h
          · rename_i w r3 _
            split at h
            · rename_i hw; subst hw
              split at h
              · rename_i hif
                obtain ⟨r3', rfl⟩ := isWord_if hif
                exact .elif hdc hdb (iCl d _ (.ident wIf) r3' t h)
              · split at h
                · simp at h
                · rename_i k hk; simp at h; subst h
                  obtain ⟨z, rest, hz0, hz⟩ := iB d _ t hk
                  subst hz0
                  exact .els hdc hdb hz
            · simp at h
          · simp at h

/-! ## Prefix to parser refusal -/

theorem nestStart_noBang (t : Tok) (rest : List Tok) (h : nestStart t = true) :
    noBang (t :: rest) = true := by
  cases t with
  | punct c j => cases c <;> simp_all [nestStart]
  | _ => rfl

theorem PAtom.noBang' {d ts t} (h : PAtom M d ts t) : noBang ts = true := by
  cases h with
  | lim _ hs => exact nestStart_noBang _ _ hs
  | paren | none | block | ite => rfl

theorem PHBlock.group {d x t} (h : PHBlock M d x t) : ∃ δ g, x = .group δ g := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem hidden_none (x : Tok) (rest : List Tok) :
    hidden .brace (.group .none [x] :: rest) = hidden .brace (x :: rest) := by
  simp [hidden, unwrap]

theorem block_none (L : List Tok → Expr → Bool) (n d : Nat) (x : Tok) (rest : List Tok) :
    block L M n d (.group .none [x] :: rest) = block L M n d (x :: rest) := by
  cases n with
  | zero => simp [block]
  | succ n => simp only [block, hidden_none]

theorem atom_lim {d t rest} (hM : M ≤ d + 1) (hs : nestStart t = true) (n : Nat) (hn : 2 ≤ n) :
    atom leadsN M n d (t :: rest) = .error (.depth t) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hnest : ∀ t', nested M d t' = .error (.depth t') := fun t' => by simp [nested]; omega
  match t, hs with
  | .group .paren g, _ => simp [atom, hnest]
  | .group .none g, _ => simp [atom, hnest]
  | .group .brace g, _ => simp [atom, hnest]
  | .group .bracket g, hs => simp [nestStart] at hs
  | .ident w, hs =>
    simp [nestStart] at hs; subst hs
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [atom, conditional, hnest]
  | .punct _ _, hs | .lit _, hs => simp [nestStart] at hs

theorem atomC' {d c a} (h : DAtom M d c a) : AtomC leadsN M d c a :=
  (below (M := M) (size c + 1)).atom d c a (by omega) h
theorem unaryC' {d c e} (h : DUnary M d c e) : UnaryC leadsN M d c e :=
  (below (M := M) (size c + 1)).unary d c e (by omega) h
theorem exprC' {d c e} (h : DExpr M d c e) : ExprC leadsN M d c e :=
  (below (M := M) (size c + 1)).expr d c e (by omega) h
theorem hblockC' {d x e} (h : DHBlock M d x e) : HBlockC leadsN M d x e :=
  (below (M := M) (size [x] + 1)).hblock d x e (by omega) h

theorem unary_of_atom {d ts t ss n} (hb : noBang ts = true)
    (h : atom leadsN M n d ts = .error (.depth t)) :
    unary leadsN M (n + 1) d (bangOps ss ++ ts) = .error (.depth t) := by
  simp [unary, bangs_app ss ts hb, h]

theorem expression_of_unary {d ts t n} (h : unary leadsN M n d ts = .error (.depth t)) :
    expression leadsN M (n + 1) d ts = .error (.depth t) := by
  simp [expression, h]

theorem expression_more {d u e ts t n} (hu : unary leadsN M n d (u ++ ts) = .ok (e, ts))
    (h : chains leadsN M n d [] [e] ts = .error (.depth t)) :
    expression leadsN M (n + 1) d (u ++ ts) = .error (.depth t) := by
  simp [expression, hu, h]

section Backward
variable (M)

def AtomF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 3 ≤ n → atom leadsN M n d ts = .error (.depth t)
def UnaryF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 4 ≤ n → unary leadsN M n d ts = .error (.depth t)
def SeqF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 1 ≤ n → ∀ dis con, chains leadsN M n d dis con ts = .error (.depth t)
def ExprF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 5 ≤ n → expression leadsN M n d ts = .error (.depth t)
def TailF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 6 ≤ n → tail leadsN M n d ts = .error (.depth t)
def HBlockF (d : Nat) (x : Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size [x] + 1 ≤ n → ∀ rest, block leadsN M n d (x :: rest) = .error (.depth t)
def IfF (d : Nat) (ts : List Tok) (t : Tok) : Prop :=
  ∀ n, 8 * size ts + 9 ≤ n → ∀ acc y, clauses leadsN M n d acc (y :: ts) = .error (.depth t)

end Backward

theorem succ_of {n k : Nat} (h : k + 1 ≤ n) : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩

theorem atom_lim' {d t rest} (hM : M ≤ d + 1) (hs : nestStart t = true) : AtomF M d (t :: rest) t :=
  fun n hn => atom_lim hM hs n (by omega)

theorem atom_paren {d g rest t} (hl : d + 1 < M) (h : ExprF M (d + 1) g t) :
    AtomF M d (.group .paren g :: rest) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by simp [size] at hn; omega)
  simp [atom, nested_lt _ hl, this]

theorem atom_none {d g rest t} (hl : d + 1 < M) (h : ExprF M (d + 1) g t) :
    AtomF M d (.group .none g :: rest) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by simp [size] at hn; omega)
  simp [atom, nested_lt _ hl, this]

theorem atom_block {d g rest t} (hl : d + 1 < M) (h : TailF M (d + 1) g t) :
    AtomF M d (.group .brace g :: rest) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by simp [size] at hn; omega)
  simp [atom, block, hidden, unwrap, nested_lt _ hl, this]

theorem atom_ite {d ts t} (hl : d + 1 < M) (h : IfF M (d + 1) ts t) :
    AtomF M d (.ident wIf :: ts) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by simp [size] at hn; omega) [] (.ident wIf)
  simp [atom, conditional, nested_lt _ hl, this]

theorem unary_mk {d ss ts t} (h : AtomF M d ts t) (hb : noBang ts = true) :
    UnaryF M d (bangOps ss ++ ts) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append] at hn
  exact unary_of_atom hb (h n (by omega))

theorem seq_andHere {d s ts t} (h : UnaryF M d ts t) : SeqF M d (andOp s ++ ts) t := by
  intro n hn dis con
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append, size_andOp] at hn
  have := h n (by omega)
  simp [chains, andOp, this]

theorem seq_orHere {d s ts t} (h : UnaryF M d ts t) : SeqF M d (orOp s ++ ts) t := by
  intro n hn dis con
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append, size_orOp] at hn
  have := h n (by omega)
  simp [chains, orOp, this]

theorem seq_andMore {d s u e ts t} (hu : DUnary M d u e) (h : SeqF M d ts t) :
    SeqF M d (andOp s ++ u ++ ts) t := by
  intro n hn dis con
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append, size_append, size_andOp] at hn
  have h1 := unaryC' hu n (by omega) ts
  have h2 := h n (by omega) dis (con ++ [e])
  simp only [andOp, List.cons_append, List.nil_append, List.append_assoc]
  simp only [chains, h1, h2]

theorem seq_orMore {d s u e ts t} (hu : DUnary M d u e) (h : SeqF M d ts t) :
    SeqF M d (orOp s ++ u ++ ts) t := by
  intro n hn dis con
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append, size_append, size_orOp] at hn
  have h1 := unaryC' hu n (by omega) ts
  have h2 := h n (by omega) (dis ++ [chain .and con]) [e]
  simp only [orOp, List.cons_append, List.nil_append, List.append_assoc]
  simp only [chains, h1, h2]

theorem expr_first {d ts t} (h : UnaryF M d ts t) : ExprF M d ts t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  exact expression_of_unary (h n (by omega))

theorem expr_more {d u e ts t} (hu : DUnary M d u e) (h : SeqF M d ts t) :
    ExprF M d (u ++ ts) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append] at hn
  exact expression_more (unaryC' hu n (by omega) ts) (h n (by omega) [] [e])

theorem tail_first {d ss ts t} (h : AtomF M d ts t) (hb : noBang ts = true) :
    TailF M d (bangOps ss ++ ts) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have hE := expr_first (unary_mk (ss := ss) h hb) n (by omega)
  cases ss with
  | cons s ss => rw [tail.eq_def]; simpa [bangOps] using hE
  | nil =>
    simp only [bangOps, List.map_nil, List.nil_append] at hE hn ⊢
    have hA := h (n + 1) (by omega)
    have hA' := h n (by omega)
    rw [tail.eq_def]; dsimp only
    split
    · rename_i w tl
      split
      · rename_i hw; subst hw
        simpa [atom] using hA
      · exact hE
    · exact hA'
    · simp [hA']
    · exact hE

theorem tail_more {d u a ts t} (hu : DUnary M d u a) (hl : leadsSpec (u ++ ts) a = false)
    (h : SeqF M d ts t) : TailF M d (u ++ ts) t := by
  intro n hn
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have hE := expr_more hu h n (by omega)
  rw [size_append] at hn
  cases hu with
  | @not _ ss c a' hss ha =>
    cases ss with
    | nil => exact absurd rfl hss
    | cons s ss => rw [tail.eq_def]; simpa [bangOps] using hE
  | atom ha =>
    cases ha with
    | tt => rw [tail.eq_def]; simpa [wTrue, wIf] using hE
    | ff => rw [tail.eq_def]; simpa [wFalse, wIf] using hE
    | @name _ w hw =>
      have hw' : ¬ w = wIf := by intro h; subst h; simp [wIf, Word.reserved] at hw
      rw [tail.eq_def]; simpa [hw'] using hE
    | paren _ _ => rw [tail.eq_def]; simpa using hE
    | block _ _ => simp [leadsSpec] at hl
    | ite _ _ => simp [leadsSpec] at hl
    | @none _ g x hlt hx =>
      have h1 := atomC' (DAtom.none (M := M) hlt hx) n (by simp [size] at hn ⊢; omega) ts
      have h2 := h n (by omega) [] [.group x]
      simp only [leadsSpec, List.singleton_append] at hl h1
      rw [tail.eq_def]; simp [h1, hl, h2]

theorem hblock_brace {d g t} (h : TailF M d g t) : HBlockF M d (.group .brace g) t := by
  intro n hn rest
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by simp [size] at hn; omega)
  simp [block, hidden, unwrap, this]

theorem hblock_none {d x t} (h : HBlockF M d x t) : HBlockF M d (.group .none [x]) t := by
  intro n hn rest
  rw [block_none]
  exact h n (by simp [size] at hn ⊢; omega) rest

theorem if_cond {d ts t} (h : ExprF M d ts t) : IfF M d ts t := by
  intro n hn acc y
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have := h n (by omega)
  simp [clauses, this]

theorem if_thn {d c ce x rest t} (hc : DExpr M d c ce) (hx : ∃ δ g, x = Tok.group δ g)
    (h : HBlockF M d x t) : IfF M d (c ++ x :: rest) t := by
  obtain ⟨δ, g, rfl⟩ := hx
  intro n hn acc y
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  rw [size_append, size_cons] at hn
  have h1 := exprC' hc n (by omega) _ (opAhead_group δ g rest)
  have h2 := h n (by omega) rest
  simp only [clauses, List.tail_cons, h1, h2]

theorem if_els {d c ce x te y' rest t} (hc : DExpr M d c ce) (hb : DHBlock M d x te)
    (hy : ∃ δ g, y' = Tok.group δ g) (h : HBlockF M d y' t) :
    IfF M d (c ++ x :: .ident wElse :: y' :: rest) t := by
  obtain ⟨δ, g, rfl⟩ := hb.group
  obtain ⟨δ', g', rfl⟩ := hy
  intro n hn acc y
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have hs : size (Tok.group δ g :: Tok.ident wElse :: Tok.group δ' g' :: rest) =
      size [Tok.group δ g] + 1 + size [Tok.group δ' g'] + size rest := by simp [size]; omega
  rw [size_append, hs] at hn
  have h1 := exprC' hc n (by omega) _ (opAhead_group δ g (Tok.ident wElse :: Tok.group δ' g' :: rest))
  have h2 := hblockC' hb n (by omega) (.ident wElse :: .group δ' g' :: rest)
  have h3 := h n (by omega) rest
  simp [clauses, h1, h2, h3, isWord]

theorem if_elif {d c ce x te ts t} (hc : DExpr M d c ce) (hb : DHBlock M d x te)
    (h : IfF M d ts t) : IfF M d (c ++ x :: .ident wElse :: .ident wIf :: ts) t := by
  obtain ⟨δ, g, rfl⟩ := hb.group
  intro n hn acc y
  obtain ⟨n, rfl⟩ := succ_of (n := n) (k := 0) (by omega)
  have hs : size (Tok.group δ g :: Tok.ident wElse :: Tok.ident wIf :: ts) =
      size [Tok.group δ g] + 2 + size ts := by simp [size]; omega
  rw [size_append, hs] at hn
  have h1 := exprC' hc n (by omega) _ (opAhead_group δ g (Tok.ident wElse :: Tok.ident wIf :: ts))
  have h2 := hblockC' hb n (by omega) (.ident wElse :: .ident wIf :: ts)
  have h3 := h n (by omega) (acc ++ [(ce, te)]) (.ident wIf)
  simp only [clauses, List.tail_cons, h1, h2, isWord]
  simpa using h3

mutual
theorem PAtom.parse {d ts t} : PAtom M d ts t → AtomF M d ts t
  | .lim hM hs => atom_lim' hM hs
  | .paren hl hp => atom_paren hl (PExpr.parse hp)
  | .none hl hp => atom_none hl (PExpr.parse hp)
  | .block hl hp => atom_block hl (PTail.parse hp)
  | .ite hl hp => atom_ite hl (PIf.parse hp)
theorem PUnary.parse {d ts t} : PUnary M d ts t → UnaryF M d ts t
  | .mk ha => unary_mk (PAtom.parse ha) ha.noBang'
theorem PSeq.parse {d ts t} : PSeq M d ts t → SeqF M d ts t
  | .andHere hu => seq_andHere (PUnary.parse hu)
  | .orHere hu => seq_orHere (PUnary.parse hu)
  | .andMore hu hs => seq_andMore hu (PSeq.parse hs)
  | .orMore hu hs => seq_orMore hu (PSeq.parse hs)
theorem PExpr.parse {d ts t} : PExpr M d ts t → ExprF M d ts t
  | .first hu => expr_first (PUnary.parse hu)
  | .more hu hs => expr_more hu (PSeq.parse hs)
theorem PTail.parse {d ts t} : PTail M d ts t → TailF M d ts t
  | .first (.mk ha) => tail_first (PAtom.parse ha) ha.noBang'
  | .more hu hl hs => tail_more hu hl (PSeq.parse hs)
theorem PHBlock.parse {d x t} : PHBlock M d x t → HBlockF M d x t
  | .brace hp => hblock_brace (PTail.parse hp)
  | .none hp => hblock_none (PHBlock.parse hp)
theorem PIf.parse {d ts t} : PIf M d ts t → IfF M d ts t
  | .cond hp => if_cond (PExpr.parse hp)
  | .thn hc hp => if_thn hc hp.group (PHBlock.parse hp)
  | .els hc hb hp => if_els hc hb hp.group (PHBlock.parse hp)
  | .elif hc hb hp => if_elif hc hb (PIf.parse hp)
end

/-- T5. The parser refuses for depth at token `t` exactly when the stream has a
derivation prefix that needs level `M` at `t`. -/
theorem body_depth_iff {ts : List Tok} {t : Tok} :
    body leadsN M ts = .error (.depth t) ↔ PBody M ts t := by
  constructor
  · intro h
    unfold body bodyF at h
    split at h
    · simp at h
    · simp at h
    · rename_i k hk; simp at h; subst h
      obtain ⟨x, rest, rfl, hx⟩ := (toPrefixAt (M := M) _).1 0 ts t hk
      exact ⟨x, rest, rfl, hx⟩
  · rintro ⟨x, rest, rfl, hx⟩
    have := PHBlock.parse hx (fuel (x :: rest)) (by have := size_cons x rest; simp only [fuel]; omega) rest
    simp [body, bodyF, this]

/-- A stream with a prefix needing level `M` is not derivable within `M`. -/
theorem prefix_excludes_derivation {ts : List Tok} {t : Tok} {e : Expr}
    (hp : PBody M ts t) (hd : DBody M ts e) : False := by
  have h1 := body_depth_iff.mpr hp
  rw [body_complete hd] at h1; cases h1

end VavFragment
