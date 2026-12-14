import Sound

/-!
# Completeness and uniqueness (T4, second half)

Invariant: a derivation of `c` at level `d` makes the parser, given fuel at least
`8 * size c + rank`, consume exactly `c` from `c ++ rest` and return the derived
tree, for any `rest` that the production cannot continue into (for `expression`
and `chains`: `rest` does not begin with `&&` or `||`). Ranks: `block`, `chains`,
`clauses` 1, `conditional` 2, `atom` 3, `unary` 4, `expression` 5, `tail` 6.

Proof: strong induction on `size c`; within one size, `DIf`, `DHBlock` and `DAtom`
use only smaller sizes, then `DUnary`, `DExpr` and `DTail` in that order.
-/

namespace VavFragment

variable {M : Nat}

/-! ## Sizes -/

theorem size_append : ∀ a b : List Tok, size (a ++ b) = size a + size b
  | [], b => by simp [size]
  | .group δ g :: a, b => by simp [size, size_append a b]; omega
  | .ident _ :: a, b | .punct _ _ :: a, b | .lit _ :: a, b => by
    simp [size, size_append a b]; omega

theorem size_cons (t : Tok) (ts : List Tok) : size (t :: ts) = size [t] + size ts := by
  simpa using size_append [t] ts

theorem size_group (δ : Delim) (g : List Tok) : size [.group δ g] = size g + 1 := by
  simp [size]

theorem size_one_pos (t : Tok) : 1 ≤ size [t] := by
  cases t <;> simp [size]

theorem size_bangOps : ∀ ss : List Bool, size (bangOps ss) = ss.length
  | [] => by simp [bangOps, size]
  | s :: ss => by have := size_bangOps ss; simp [bangOps, size] at this ⊢; omega

theorem size_andOp (s : Bool) : size (andOp s) = 2 := by simp [andOp, size]
theorem size_orOp (s : Bool) : size (orOp s) = 2 := by simp [orOp, size]

theorem DAtom.ne_nil {d c a} (h : DAtom M d c a) : ∃ t c', c = t :: c' := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem DAtom.noBang {d c a} (h : DAtom M d c a) (rest : List Tok) : noBang (c ++ rest) = true := by
  cases h <;> rfl

theorem DUnary.ne_nil {d c e} (h : DUnary M d c e) : 1 ≤ size c := by
  cases h with
  | atom h => obtain ⟨t, c', rfl⟩ := h.ne_nil; rw [size_cons]; have := size_one_pos t; omega
  | not _ h =>
    obtain ⟨t, c', rfl⟩ := h.ne_nil; rw [size_append, size_cons]; have := size_one_pos t; omega

theorem DHBlock.group {d t e} (h : DHBlock M d t e) : ∃ δ g, t = .group δ g := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem DHBlock.unwrap {d t e} : DHBlock M d t e →
    ∃ g, VavFragment.unwrap [t] = [.group .brace g] ∧ DTail M d g e ∧ size g + 1 ≤ size [t]
  | .brace h => ⟨_, by simp [VavFragment.unwrap], h, by simp [size]⟩
  | .none h => by
    obtain ⟨g, h1, h2, h3⟩ := DHBlock.unwrap h
    exact ⟨g, by simpa [VavFragment.unwrap] using h1, h2, by simp [size] at h3 ⊢; omega⟩

theorem opAhead_group (δ : Delim) (g rest : List Tok) : opAhead (.group δ g :: rest) = false := rfl

/-! ## From `DOr` to `Cont` -/

theorem conj_cont {d pc es} : DConj M d pc es →
    ∃ u1 e1 es' tl, pc = u1 ++ tl ∧ es = e1 :: es' ∧ DUnary M d u1 e1 ∧
      ∀ k dis con e, Cont M d k dis (con ++ es') e → Cont M d (tl ++ k) dis con e
  | .one h => ⟨_, _, [], [], by simp, rfl, h, fun k dis con e hk => by simpa using hk⟩
  | .cons s hu hc => by
    obtain ⟨u1, e1, es', tl, rfl, rfl, hu1, hk⟩ := conj_cont hc
    refine ⟨_, _, _, andOp s ++ u1 ++ tl, by simp [List.append_assoc], rfl, hu, ?_⟩
    intro k dis con e hc'
    have := Cont.and s hu1 (hk k dis (con ++ [e1]) e (by simpa using hc'))
    simpa [List.append_assoc] using this

theorem or_cont {d ts ess} : DOr M d ts ess →
    ∃ u1 e1 tl, ts = u1 ++ tl ∧ DUnary M d u1 e1 ∧
      ∀ dis, Cont M d tl dis [e1] (chain .or (dis ++ ess.map (chain .and)))
  | .one hc => by
    obtain ⟨u1, e1, es', tl, rfl, rfl, hu1, hk⟩ := conj_cont hc
    exact ⟨u1, e1, tl, rfl, hu1, fun dis => by simpa using hk [] dis [e1] _ Cont.stop⟩
  | .cons s hc ho => by
    obtain ⟨u1, e1, es', tl, rfl, rfl, hu1, hk⟩ := conj_cont hc
    obtain ⟨u1', e1', tl', rfl, hu1', hk'⟩ := or_cont ho
    refine ⟨u1, e1, tl ++ orOp s ++ u1' ++ tl', by simp [List.append_assoc], hu1, ?_⟩
    intro dis
    have := hk (orOp s ++ u1' ++ tl') dis [e1] _
      (Cont.or s hu1' (by simpa [List.append_assoc] using hk' (dis ++ [chain .and ([e1] ++ es')])))
    simpa [List.append_assoc] using this

/-! ## What completeness asserts, per function -/

section
variable (L : List Tok → Expr → Bool) (M : Nat)

def AtomC (d : Nat) (c : List Tok) (a : Expr) : Prop :=
  ∀ n, 8 * size c + 3 ≤ n → ∀ rest, atom L M n d (c ++ rest) = .ok (a, rest)
def UnaryC (d : Nat) (c : List Tok) (e : Expr) : Prop :=
  ∀ n, 8 * size c + 4 ≤ n → ∀ rest, unary L M n d (c ++ rest) = .ok (e, rest)
def ExprC (d : Nat) (c : List Tok) (e : Expr) : Prop :=
  ∀ n, 8 * size c + 5 ≤ n → ∀ rest, opAhead rest = false →
    expression L M n d (c ++ rest) = .ok (e, rest)
def TailC (d : Nat) (c : List Tok) (e : Expr) : Prop :=
  ∀ n, 8 * size c + 6 ≤ n → tail L M n d c = .ok (e, [])
def HBlockC (d : Nat) (t : Tok) (e : Expr) : Prop :=
  ∀ n, 8 * size [t] + 1 ≤ n → ∀ rest, block L M n d (t :: rest) = .ok (e, rest)
def IfC (d : Nat) (c : List Tok) (cs : List (Expr × Expr)) (o : Expr) : Prop :=
  ∀ n, 8 * size c + 9 ≤ n → ∀ x acc rest,
    clauses L M n d acc (x :: c ++ rest) = .ok (.ite (acc ++ cs) o, rest)

/-- Completeness for every derivation of size below `s`. -/
structure Below (s : Nat) : Prop where
  atom : ∀ d c a, size c < s → DAtom M d c a → AtomC L M d c a
  unary : ∀ d c e, size c < s → DUnary M d c e → UnaryC L M d c e
  expr : ∀ d c e, size c < s → DExpr M d c e → ExprC L M d c e
  tail : ∀ d c e, size c < s → DTail M d c e → TailC L M d c e
  hblock : ∀ d t e, size [t] < s → DHBlock M d t e → HBlockC L M d t e
  ifs : ∀ d c cs o, size c < s → DIf M d c cs o → IfC L M d c cs o

end

section
variable {L : List Tok → Expr → Bool}

theorem chains_stop {n d dis con ts} (h : opAhead ts = false) :
    chains L M (n + 1) d dis con ts = .ok (chain .or (dis ++ [chain .and con]), ts) := by
  rw [chains.eq_def]; dsimp only
  split
  · simp [opAhead] at h
  · simp [opAhead] at h
  · rfl

theorem Cont.parse {d c dis con e} (h : Cont M d c dis con e)
    (hU : ∀ u e, size u ≤ size c → DUnary M d u e → UnaryC L M d u e) :
    ∀ n, 8 * size c + 1 ≤ n → ∀ rest, opAhead rest = false →
      chains L M n d dis con (c ++ rest) = .ok (e, rest) := by
  induction h with
  | stop =>
    intro n hn rest hr
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simpa using chains_stop hr
  | @and u e c dis con r s hu _ ih =>
    intro n hn rest hr
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hs : size (andOp s ++ u ++ c) = 2 + size u + size c := by
      simp [size_append, size_andOp]; omega
    have h1 := hU u e (by omega) hu n (by omega) (c ++ rest)
    have h2 := ih (fun u' e' hs' hu' => hU u' e' (by omega) hu') n (by omega) rest hr
    simp only [andOp, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 ⊢
    simp only [chains, h1, h2]
  | @or u e c dis con r s hu _ ih =>
    intro n hn rest hr
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hs : size (orOp s ++ u ++ c) = 2 + size u + size c := by
      simp [size_append, size_orOp]; omega
    have h1 := hU u e (by omega) hu n (by omega) (c ++ rest)
    have h2 := ih (fun u' e' hs' hu' => hU u' e' (by omega) hu') n (by omega) rest hr
    simp only [orOp, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 ⊢
    simp only [chains, h1, h2]

theorem hblock_step {s d t e} (B : Below L M s) (hs : size [t] ≤ s) (h : DHBlock M d t e) :
    HBlockC L M d t e := by
  intro n hn rest
  obtain ⟨g, hu, ht, hg⟩ := h.unwrap
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := B.tail d g e (by omega) ht n (by omega)
  simp [block, hidden, hu, this]

theorem if_step {s} (B : Below L M s) (k : Nat) : ∀ {d c cs o}, size c ≤ k → size c ≤ s →
    DIf M d c cs o → IfC L M d c cs o := by
  induction k with
  | zero =>
    intro d c cs o hk _ h
    cases h with
    | last _ ht _ => obtain ⟨δ, g, rfl⟩ := ht.group; simp [size_append, size] at hk
    | more _ ht _ => obtain ⟨δ, g, rfl⟩ := ht.group; simp [size_append, size] at hk
  | succ k ih =>
    intro d c' cs' o' hk hs h
    cases h with
    | @last _ c ce t te t' oe hc ht ht' =>
      intro n hn x acc rest
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hsz : size (c ++ t :: .ident wElse :: [t']) = size c + size [t] + 1 + size [t'] := by
        rw [size_append, size_cons t, size_cons (.ident wElse)]; simp [size]; omega
      have h1 := B.expr d c ce (by have := size_one_pos t; omega) hc n (by omega)
        (t :: .ident wElse :: t' :: rest) (by obtain ⟨δ, g, rfl⟩ := ht.group; rfl)
      have h2 := B.hblock d t te (by have := size_one_pos t; omega) ht n (by omega)
        (.ident wElse :: t' :: rest)
      have h3 := B.hblock d t' o' (by have := size_one_pos t'; omega) ht' n (by omega) rest
      obtain ⟨δ', g', rfl⟩ := ht'.group
      simp only [List.cons_append, List.append_assoc, List.nil_append] at h1 ⊢
      simp only [clauses, List.tail_cons, h1, h2, h3, isWord, if_true]
      simp
    | @more _ c ce t te ts cs o hc ht hi =>
      intro n hn x acc rest
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hsz : size (c ++ t :: .ident wElse :: .ident wIf :: ts) =
          size c + size [t] + 2 + size ts := by
        rw [size_append, size_cons t, size_cons (.ident wElse), size_cons (.ident wIf)]; simp [size]; omega
      have h1 := B.expr d c ce (by have := size_one_pos t; omega) hc n (by omega)
        (t :: .ident wElse :: .ident wIf :: ts ++ rest) (by obtain ⟨δ, g, rfl⟩ := ht.group; rfl)
      have h2 := B.hblock d t te (by have := size_one_pos t; omega) ht n (by omega)
        (.ident wElse :: .ident wIf :: ts ++ rest)
      have h3 := ih (by have := size_one_pos t; omega) (by have := size_one_pos t; omega) hi n
        (by have := size_one_pos t; omega) (.ident wIf) (acc ++ [(ce, te)]) rest
      simp only [List.cons_append, List.append_assoc, List.nil_append] at h1 h2 h3 ⊢
      simp only [clauses, List.tail_cons, h1, h2, isWord]
      simpa using h3


theorem nested_lt {M d : Nat} (t : Tok) (h : d + 1 < M) : nested M d t = .ok (d + 1) := by
  simp [nested, h]

theorem cond_step {s d c cs o} (B : Below L M s) (hs : size (.ident wIf :: c) ≤ s)
    (hlt : d + 1 < M) (hi : DIf M (d + 1) c cs o) :
    ∀ n, 8 * size (.ident wIf :: c) + 2 ≤ n → ∀ rest,
      conditional L M n d (.ident wIf :: c ++ rest) = .ok (.ite cs o, rest) := by
  intro n hn rest
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsz : size (.ident wIf :: c) = size c + 1 := by simp [size]
  have := if_step B (size c) (Nat.le_refl _) (by omega) hi n (by omega) (.ident wIf) [] rest
  simp only [conditional, nested_lt _ hlt]
  simpa using this

theorem atom_step {s d c a} (B : Below L M s) (hs : size c ≤ s) (h : DAtom M d c a) :
    AtomC L M d c a := by
  intro n hn rest
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  cases h with
  | tt => simp [atom, wTrue, wIf]
  | ff => simp [atom, wTrue, wIf, wFalse]
  | @name _ w hw =>
    cases w with
    | res i => simp [Word.reserved] at hw
    | id k => simp [atom, wTrue, wIf, wFalse, Word.reserved]
  | @paren _ g e hlt he =>
    have := B.expr (d + 1) g e (by simp [size] at hs; omega) he n (by simp [size] at hn; omega) [] rfl
    simp only [List.append_nil] at this
    simp [atom, nested_lt _ hlt, this]
  | @none _ g e hlt he =>
    have := B.expr (d + 1) g e (by simp [size] at hs; omega) he n (by simp [size] at hn; omega) [] rfl
    simp only [List.append_nil] at this
    simp [atom, nested_lt _ hlt, this]
  | @block _ g e hlt ht =>
    have := hblock_step B hs (.brace ht) n (by omega) rest
    simp [atom, nested_lt _ hlt, this]
  | @ite _ c cs o hlt hi =>
    have := cond_step B hs hlt hi n (by omega) rest
    simp only [List.cons_append] at this
    simp [atom, this]

theorem unary_step {d u e} (hA : ∀ c a, size c ≤ size u → DAtom M d c a → AtomC L M d c a)
    (h : DUnary M d u e) : UnaryC L M d u e := by
  intro n hn rest
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  cases h with
  | atom ha =>
    have hb := bangs_app [] (u ++ rest) (ha.noBang rest)
    simp only [bangOps, List.map_nil, List.nil_append, List.length_nil] at hb
    have := hA u e (Nat.le_refl _) ha n (by omega) rest
    simp [unary, hb, this]
  | @not _ ss c a hss ha =>
    have hb := bangs_app ss (c ++ rest) (ha.noBang rest)
    have hsz : size (bangOps ss ++ c) = ss.length + size c := by
      rw [size_append, size_bangOps]
    have := hA c a (by omega) ha n (by omega) rest
    have hl : ss.length ≠ 0 := by intro h0; exact hss (List.eq_nil_of_length_eq_zero h0)
    simp [unary, List.append_assoc, hb, this, hl]

theorem expr_step {d c e} (hU : ∀ u e, size u ≤ size c → DUnary M d u e → UnaryC L M d u e)
    (h : DExpr M d c e) : ExprC L M d c e := by
  intro n hn rest hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  cases h with
  | mk ho =>
    obtain ⟨u1, e1, tl, rfl, hu1, hk⟩ := or_cont ho
    have hsz := size_append u1 tl
    have h1 := hU u1 e1 (by omega) hu1 n (by omega) (tl ++ rest)
    have h2 := (hk []).parse (L := L) (fun u e hs hu => hU u e (by omega) hu) n (by omega) rest hr
    simp only [List.nil_append] at h2
    simp [expression, List.append_assoc, h1, h2]

end

theorem DExpr.size_pos {d c e} (h : DExpr M d c e) : 1 ≤ size c := by
  cases h with
  | mk ho =>
    obtain ⟨u1, e1, tl, rfl, hu1, _⟩ := or_cont ho
    have := hu1.ne_nil; rw [size_append]; omega

theorem tail_step {s d c e} (B : Below leadsN M s) (hs : size c ≤ s)
    (hA : ∀ c' a, size c' ≤ size c → DAtom M d c' a → AtomC leadsN M d c' a)
    (hE : ∀ c' e, size c' ≤ size c → DExpr M d c' e → ExprC leadsN M d c' e)
    (hU : ∀ u e, size u ≤ size c → DUnary M d u e → UnaryC leadsN M d u e)
    (h : DTail M d c e) : TailC leadsN M d c e := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  cases h with
  | exc ha hls =>
    cases ha with
    | tt => simp [leadsSpec, wTrue, wIf] at hls
    | ff => simp [leadsSpec, wFalse, wIf] at hls
    | name hw => simp only [leadsSpec, decide_eq_true_eq] at hls; subst hls; simp [wIf, Word.reserved] at hw
    | paren _ _ => simp [leadsSpec] at hls
    | @none _ g x hlt hx =>
      have := hA _ _ (Nat.le_refl _) (.none hlt hx) n (by omega) []
      simp only [List.append_nil] at this
      simp only [leadsSpec] at hls
      rw [tail.eq_def]; simp [this, hls]
    | @block _ g x hlt hx =>
      have := hA _ _ (Nat.le_refl _) (.block hlt hx) n (by omega) []
      simp only [List.append_nil] at this
      rw [tail.eq_def]; simp [this]
    | @ite _ c' cs o hlt hi =>
      have := cond_step B hs hlt hi n (by omega) []
      simp only [List.append_nil] at this
      rw [tail.eq_def]; simp [this]
  | expr he hls =>
    have hE' := hE c e (Nat.le_refl _) he n (by omega) [] rfl
    simp only [List.append_nil] at hE'
    match c, he, hls, hE', hA, hU, hs with
    | [], he, _, _, _, _, _ => have := he.size_pos; simp [size] at this
    | .ident w :: tl, _, hls, hE', _, _, _ =>
      have hw : ¬ w = wIf := by intro h; subst h; simp [leadsSpec] at hls
      rw [tail.eq_def]; simp [hw, hE']
    | .group .brace g :: tl, _, hls, _, _, _, _ => simp [leadsSpec] at hls
    | .group .none g :: tl, he, hls, _, hA, hU, _ =>
      cases he with
      | mk ho =>
        obtain ⟨u1, e1, tl', h0, hu1, hk⟩ := or_cont ho
        have hcont := hk []
        simp only [List.nil_append] at hcont
        cases hu1 with
        | atom ha =>
          obtain ⟨hu1eq, htl, x, hx⟩ := DAtom.head_none ha h0.symm
          subst hu1eq; subst hx; subst htl
          have hl := hcont.lead_single
          have hN : leadsN g (.group x) = false := by
            simp only [leadsSpec] at hls; rw [hl] at hls; simpa [lead] using hls
          have hsz : size (Tok.group .none g :: tl') = size g + 1 + size tl' := by simp [size]
          have hsz1 : size [Tok.group .none g] = size g + 1 := size_group _ _
          have h1 := hA _ _ (by rw [hsz1, hsz]; omega) ha n (by rw [hsz1]; rw [hsz] at hn; omega) tl'
          have h2 := hcont.parse (L := leadsN) (fun u e hs hu => hU u e
            (by rw [hsz]; omega) hu) n (by rw [hsz] at hn; omega) [] rfl
          simp only [List.append_nil] at h2
          rw [tail.eq_def]; simp only [List.singleton_append] at h1; simp [h1, hN, h2]
        | @not _ ss c' a hss ha =>
          obtain ⟨t, c'', rfl⟩ := ha.ne_nil
          cases ss with
          | nil => exact absurd rfl hss
          | cons s ss => simp [bangOps] at h0
    | .group .paren g :: tl, _, _, hE', _, _, _ | .group .bracket g :: tl, _, _, hE', _, _, _
    | .punct p j :: tl, _, _, hE', _, _, _ | .lit b :: tl, _, _, hE', _, _, _ =>
      rw [tail.eq_def]; simp [hE']

/-- Completeness for every derivation of size below `s`. -/
theorem below (s : Nat) : Below leadsN M s := by
  induction s with
  | zero => exact ⟨by intros; omega, by intros; omega, by intros; omega, by intros; omega,
      by intros; omega, by intros; omega⟩
  | succ s B =>
    have hA : ∀ d c a, size c ≤ s → DAtom M d c a → AtomC leadsN M d c a :=
      fun d c a hs h => atom_step B hs h
    have hU : ∀ d u e, size u ≤ s → DUnary M d u e → UnaryC leadsN M d u e :=
      fun d u e hs h => unary_step (fun c a h' ha => hA d c a (by omega) ha) h
    have hE : ∀ d c e, size c ≤ s → DExpr M d c e → ExprC leadsN M d c e :=
      fun d c e hs h => expr_step (fun u e' h' hu => hU d u e' (by omega) hu) h
    exact ⟨fun d c a hs h => hA d c a (by omega) h,
      fun d c e hs h => hU d c e (by omega) h,
      fun d c e hs h => hE d c e (by omega) h,
      fun d c e hs h => tail_step B (by omega) (fun c' a h' ha => hA d c' a (by omega) ha)
        (fun c' e' h' he => hE d c' e' (by omega) he) (fun u e' h' hu => hU d u e' (by omega) hu) h,
      fun d t e hs h => hblock_step B (by omega) h,
      fun d c cs o hs h => if_step B (size c) (Nat.le_refl _) (by omega) h⟩

end VavFragment
