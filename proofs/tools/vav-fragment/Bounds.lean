import Frames

/-!
# T2 for flat streams, T3 tree height

* A body whose stream has no group and no `if` runs at most 6 frames deep.
* Every derived tree at level `d` has height (in `Expr` nodes) at most `4 (M - d)`:
  per level at most `Or`, `And`, `Not` and one atom node.
-/

namespace VavFragment

variable {L : List Tok → Expr → Bool} {M : Nat}

/-! ## Flat streams -/

/-- No group and no `if`. -/
def flat : List Tok → Bool
  | [] => true
  | .group _ _ :: _ => false
  | .ident w :: ts => !decide (w = wIf) && flat ts
  | .punct _ _ :: ts => flat ts
  | .lit _ :: ts => flat ts

theorem flat_suffix : ∀ (c r : List Tok), flat (c ++ r) = true → flat r = true
  | [], _, h => h
  | .group _ _ :: _, _, h => by simp [flat] at h
  | .ident _ :: c, r, h => by simp [flat] at h; exact flat_suffix c r h.2
  | .punct _ _ :: c, r, h => by simp [flat] at h; exact flat_suffix c r h
  | .lit _ :: c, r, h => by simp [flat] at h; exact flat_suffix c r h

theorem flat_bangs (ts : List Tok) (h : flat ts = true) : flat (bangs ts).2 = true := by
  obtain ⟨ss, hs, _⟩ := bangs_spec ts
  rw [hs] at h; exact flat_suffix _ _ h

def FlatAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ fr d ts, flat ts = true → (atomI L M n fr d ts).peak ≤ fr) ∧
  (∀ fr d ts, flat ts = true → (unaryI L M n fr d ts).peak ≤ fr + 1) ∧
  (∀ fr d dis con ts, flat ts = true → (chainsI L M n fr d dis con ts).peak ≤ fr + 2) ∧
  (∀ fr d ts, flat ts = true → (expressionI L M n fr d ts).peak ≤ fr + 3) ∧
  (∀ fr d ts, flat ts = true → (tailI L M n fr d ts).peak ≤ fr + 4)

theorem flatAt (hL : ∀ g a, L g a = false → leadsN g a = false) : ∀ n, FlatAt L M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [atomI, unaryI, chainsI,
      expressionI, tailI]
  | succ n ih =>
    obtain ⟨iA, iU, iC, iE, iT⟩ := ih
    obtain ⟨_, _, _, _, sU, _, _, _⟩ := soundAt (M := M) hL n
    obtain ⟨_, _, _, _, qU, _, _, _⟩ := sameAt (L := L) (M := M) n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro fr d ts hf
      rw [atomI.eq_def]; dsimp only
      split
      · rename_i w rest
        have hw : ¬ w = wIf := by intro h; subst h; simp [flat] at hf
        simp only [hw, if_false]
        split
        · simp
        · split
          · simp
          · split <;> simp
      · simp [flat] at hf
      · simp
    · intro fr d ts hf
      simp only [unaryI]
      have := iA (fr + 1) d _ (flat_bangs ts hf)
      simp only [Nat.max_le]; omega
    · intro fr d dis con ts hf
      have key : ∀ rest u rest', flat rest = true →
          (unaryI L M n (fr + 1) d rest).res = .ok (u, rest') → flat rest' = true := by
        intro rest u rest' hr h
        rw [qU] at h
        obtain ⟨c, rfl, _⟩ := sU d rest u rest' h
        exact flat_suffix _ _ hr
      rw [chainsI.eq_def]; dsimp only
      split
      · rename_i s rest
        have hr : flat rest = true := by simpa [flat] using hf
        have := iU (fr + 1) d rest hr
        split
        · rename_i u rest' hu
          have := iC fr d dis (con ++ [u]) rest' (key rest u rest' hr hu)
          simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · rename_i s rest
        have hr : flat rest = true := by simpa [flat] using hf
        have := iU (fr + 1) d rest hr
        split
        · rename_i u rest' hu
          have := iC fr d (dis ++ [chain .and con]) [u] rest' (key rest u rest' hr hu)
          simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · simp
    · intro fr d ts hf
      simp only [expressionI]
      have := iU (fr + 1) d ts hf
      split
      · rename_i u rest hu
        rw [qU] at hu
        obtain ⟨c, rfl, _⟩ := sU d _ u rest hu
        have := iC (fr + 1) d [] [u] rest (flat_suffix _ _ hf)
        simp only [Nat.max_le]; omega
      · simp only [Nat.max_le]; omega
    · intro fr d ts hf
      have := iE (fr + 1) d ts hf
      rw [tailI.eq_def]; dsimp only
      split
      · rename_i w tl
        have hw : ¬ w = wIf := by intro h; subst h; simp [flat] at hf
        simp only [hw, if_false, Nat.max_le]; omega
      · simp [flat] at hf
      · simp [flat] at hf
      · simp only [Nat.max_le]; omega

/-- T2, flat streams: a body `C(g)` with no group and no `if` in `g` runs at most 6
frames deep, whatever the length of `g`. -/
theorem body_frames_flat (hL : ∀ g a, L g a = false → leadsN g a = false) (n : Nat)
    (g : List Tok) (hg : flat g = true) : (bodyI L M n [.group .brace g]).peak ≤ 6 := by
  simp only [bodyI]
  cases n with
  | zero => simp [blockI]
  | succ n =>
    simp only [blockI, hidden, unwrap, if_true]
    have := (flatAt (M := M) hL n).2.2.2.2 (1 + 1) 0 g hg
    simp only [Nat.max_le]; omega

/-! ## T3: tree height -/

mutual
def height : Expr → Nat
  | .lit _ => 1
  | .name _ => 1
  | .not _ e => height e + 1
  | .and es => heightL es + 1
  | .or es => heightL es + 1
  | .ite cs o => max (heightC cs) (height o) + 1
  | .group e => height e + 1
  | .block e => height e + 1
def heightL : List Expr → Nat
  | [] => 0
  | e :: es => max (height e) (heightL es)
def heightC : List (Expr × Expr) → Nat
  | [] => 0
  | (c, t) :: cs => max (max (height c) (height t)) (heightC cs)
end

theorem height_chain_and (e : Expr) (es : List Expr) :
    height (chain .and (e :: es)) ≤ heightL (e :: es) + 1 := by
  cases es <;> simp [chain, height, heightL]

theorem height_chain_or (e : Expr) (es : List Expr) :
    height (chain .or (e :: es)) ≤ heightL (e :: es) + 1 := by
  cases es <;> simp [chain, height, heightL]

theorem DConj.ne_nil' {d c es} (h : DConj M d c es) : ∃ e es', es = e :: es' := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem DOr.ne_nil' {d c ess} (h : DOr M d c ess) : ∃ es ess', ess = es :: ess' := by
  cases h <;> exact ⟨_, _, rfl⟩

mutual
theorem DTail.height_le {d c e} : DTail M d c e → d < M → height e ≤ 4 * (M - d)
  | .exc ha _, hd => by have := ha.height_le hd; omega
  | .expr he _, hd => he.height_le hd
theorem DExpr.height_le {d c e} : DExpr M d c e → d < M → height e ≤ 4 * (M - d)
  | .mk ho, hd => by
    have := ho.height_le hd
    obtain ⟨es, ess', rfl⟩ := ho.ne_nil'
    have := height_chain_or (chain .and es) (ess'.map (chain .and))
    simp only [List.map_cons] at *; omega
theorem DOr.height_le {d c ess} : DOr M d c ess → d < M →
    heightL (ess.map (chain .and)) + 1 ≤ 4 * (M - d)
  | .one hc, hd => by
    have := hc.height_le hd
    obtain ⟨e, es', rfl⟩ := hc.ne_nil'
    have := height_chain_and e es'
    simp [heightL] at *; omega
  | .cons _ hc ho, hd => by
    have h1 := hc.height_le hd
    have h2 := ho.height_le hd
    obtain ⟨e, es', rfl⟩ := hc.ne_nil'
    have := height_chain_and e es'
    simp only [List.map_cons, heightL] at *; omega
theorem DConj.height_le {d c es} : DConj M d c es → d < M → heightL es + 2 ≤ 4 * (M - d)
  | .one hu, hd => by have := hu.height_le hd; simp [heightL]; omega
  | .cons _ hu hc, hd => by
    have := hu.height_le hd; have := hc.height_le hd; simp only [heightL]; omega
theorem DUnary.height_le {d c e} : DUnary M d c e → d < M → height e + 2 ≤ 4 * (M - d)
  | .atom ha, hd => by have := ha.height_le hd; omega
  | .not _ ha, hd => by have := ha.height_le hd; simp only [height]; omega
theorem DAtom.height_le {d c a} : DAtom M d c a → d < M → height a + 3 ≤ 4 * (M - d)
  | .tt, hd | .ff, hd | .name _, hd => by simp only [height]; omega
  | .paren hl he, _ => by have := he.height_le hl; simp only [height]; omega
  | .none hl he, _ => by have := he.height_le hl; simp only [height]; omega
  | .block hl ht, _ => by have := ht.height_le hl; simp only [height]; omega
  | .ite hl hi, _ => by
    have := hi.height_le hl; simp only [height]; omega
theorem DIf.height_le {d c cs o} : DIf M d c cs o → d < M →
    heightC cs ≤ 4 * (M - d) ∧ height o ≤ 4 * (M - d)
  | .last hc ht ht', hd => by
    have := hc.height_le hd; have := ht.height_le hd; have := ht'.height_le hd
    simp only [heightC]; omega
  | .more hc ht hi, hd => by
    have := hc.height_le hd; have := ht.height_le hd; have := hi.height_le hd
    simp only [heightC]; omega
theorem DHBlock.height_le {d t e} : DHBlock M d t e → d < M → height e ≤ 4 * (M - d)
  | .brace h, hd => h.height_le hd
  | .none h, hd => h.height_le hd
end

/-- T3. Every tree the parser returns has height at most `4 M` (`128` at `MAX_DEPTH`),
so recursive drop and printing visit at most that many nested `Expr` nodes. -/
theorem body_height (hL : ∀ g a, L g a = false → leadsN g a = false) (hM : 0 < M)
    {ts : List Tok} {e : Expr} (h : body L M ts = .ok e) : height e ≤ 4 * M := by
  obtain ⟨t, _, ht⟩ := body_sound hL h
  simpa using ht.height_le hM

end VavFragment
