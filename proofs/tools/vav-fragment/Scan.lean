import Bounds

/-!
# T7: depth refusals and the scan

Invariant: a call at level `d` refused for depth has `M ≤ d + nest + ifs` of the
stream it read (`block`: `M + 1 ≤ ...`, as its own group adds no level). Each level
is entered through a `P`, `N` or brace group token, or an `if` token.

So the depth bound needs no scan (T2 already holds for every stream), and under a
scan that admits at most `G` nested groups with `G ≤ M`, a depth refusal needs at
least one `if`, more precisely `ifs ≥ M + 1 - nest`.
-/

namespace VavFragment

variable {L : List Tok → Expr → Bool} {M : Nat}

theorem nest_append : ∀ c r : List Tok, nest (c ++ r) = max (nest c) (nest r)
  | [], r => by simp [nest]
  | .group _ g :: c, r => by simp [nest, nest_append c r, Nat.max_assoc]
  | .ident _ :: c, r | .punct _ _ :: c, r | .lit _ :: c, r => by simp [nest, nest_append c r]

theorem ifs_append : ∀ c r : List Tok, ifs (c ++ r) = ifs c + ifs r
  | [], r => by simp [ifs]
  | .group _ g :: c, r => by simp [ifs, ifs_append c r]; omega
  | .ident w :: c, r => by simp [ifs, ifs_append c r]; omega
  | .punct _ _ :: c, r | .lit _ :: c, r => by simp [ifs, ifs_append c r]

theorem unwrap_nest : ∀ (t : Tok) (g : List Tok), unwrap [t] = [.group .brace g] →
    nest g + 1 ≤ nest [t] ∧ ifs g ≤ ifs [t]
  | .group .brace g', g, h => by simp [unwrap] at h; subst h; simp [nest, ifs]
  | .group .none [t'], g, h => by
    simp only [unwrap] at h; have := unwrap_nest t' g h; simp [nest, ifs] at this ⊢; omega
  | .group .none [], g, h => by simp [unwrap] at h
  | .group .none (_ :: _ :: _), g, h => by simp [unwrap] at h
  | .group .paren _, _, h | .group .bracket _, _, h => by simp [unwrap] at h
  | .ident _, _, h | .punct _ _, _, h | .lit _, _, h => by simp [unwrap] at h

/-- Each function's depth refusals. -/
def DepthAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ d ts t, block L M n d ts = .error (.depth t) → M + 1 ≤ d + nest ts + ifs ts) ∧
  (∀ d ts t, tail L M n d ts = .error (.depth t) → M ≤ d + nest ts + ifs ts) ∧
  (∀ d ts t, expression L M n d ts = .error (.depth t) → M ≤ d + nest ts + ifs ts) ∧
  (∀ d dis con ts t, chains L M n d dis con ts = .error (.depth t) → M ≤ d + nest ts + ifs ts) ∧
  (∀ d ts t, unary L M n d ts = .error (.depth t) → M ≤ d + nest ts + ifs ts) ∧
  (∀ d ts t, atom L M n d ts = .error (.depth t) → M ≤ d + nest ts + ifs ts) ∧
  (∀ d ts t, conditional L M n d (.ident wIf :: ts) = .error (.depth t) →
    M ≤ d + nest ts + ifs ts + 1) ∧
  (∀ d acc x ts t, clauses L M n d acc (x :: ts) = .error (.depth t) →
    M ≤ d + nest ts + ifs ts)

theorem depthAt (hL : ∀ g a, L g a = false → leadsN g a = false) : ∀ n, DepthAt L M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [block, tail,
      expression, chains, unary, atom, conditional, clauses]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    obtain ⟨sB, _, sE, _, sU, sA, _, _⟩ := soundAt (M := M) hL n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d ts t h
      simp only [block] at h
      split at h
      · simp at h
      · rename_i g rest hh
        obtain ⟨x, rfl, hu⟩ := hidden_brace hh
        have h1 := unwrap_nest x g hu
        have h2 := nest_append [x] rest
        have h3 := ifs_append [x] rest
        simp only [List.singleton_append] at h2 h3
        split at h
        · simp at h
        · simp at h
        · rename_i k hk; simp at h; subst h
          have := iT d g t hk; omega
    · intro d ts t h
      rw [tail.eq_def] at h; dsimp only at h
      split at h
      · rename_i w tl
        split at h
        · rename_i hw; subst hw
          have := iI d tl t h
          simp [nest, ifs]; omega
        · exact iE d _ t h
      · exact iA d _ t h
      · rename_i g tl
        split at h
        · rename_i a rest ha
          split at h
          · simp at h
          · obtain ⟨c, hc, _⟩ := sA d _ a rest ha
            have := iC d [] [a] rest t h
            have h2 := nest_append c rest; have h3 := ifs_append c rest
            rw [hc]; omega
        · rename_i k hk; simp at h; subst h; exact iA d _ t hk
      · exact iE d _ t h
    · intro d ts t h
      simp only [expression] at h
      split at h
      · rename_i u rest hu
        obtain ⟨c, rfl, _⟩ := sU d _ u rest hu
        have := iC d [] [u] rest t h
        have h2 := nest_append c rest; have h3 := ifs_append c rest
        omega
      · rename_i k hk; simp at h; subst h; exact iU d ts t hk
    · intro d dis con ts t h
      rw [chains.eq_def] at h; dsimp only at h
      split at h
      · rename_i s rest
        have hs1 : nest (Tok.punct .amp true :: Tok.punct .amp s :: rest) = nest rest := by
          simp [nest]
        have hs2 : ifs (Tok.punct .amp true :: Tok.punct .amp s :: rest) = ifs rest := by
          simp [ifs]
        rw [hs1, hs2]
        split at h
        · rename_i u rest' hu
          obtain ⟨c, rfl, _⟩ := sU d _ u rest' hu
          have := iC d _ _ rest' t h
          have h2 := nest_append c rest'; have h3 := ifs_append c rest'
          omega
        · rename_i k hk; simp at h; subst h; exact iU d rest t hk
      · rename_i s rest
        have hs1 : nest (Tok.punct .pipe true :: Tok.punct .pipe s :: rest) = nest rest := by
          simp [nest]
        have hs2 : ifs (Tok.punct .pipe true :: Tok.punct .pipe s :: rest) = ifs rest := by
          simp [ifs]
        rw [hs1, hs2]
        split at h
        · rename_i u rest' hu
          obtain ⟨c, rfl, _⟩ := sU d _ u rest' hu
          have := iC d _ _ rest' t h
          have h2 := nest_append c rest'; have h3 := ifs_append c rest'
          omega
        · rename_i k hk; simp at h; subst h; exact iU d rest t hk
      · simp at h
    · intro d ts t h
      simp only [unary] at h
      obtain ⟨ss, hs, _⟩ := bangs_spec ts
      have h2 := nest_append (bangOps ss) (bangs ts).2
      have h3 := ifs_append (bangOps ss) (bangs ts).2
      rw [← hs] at h2 h3
      split at h
      · simp at h
      · rename_i k hk; simp at h; subst h
        have := iA d _ t hk; omega
    · intro d ts t h
      rw [atom.eq_def] at h; dsimp only at h
      split at h
      · rename_i w rest
        split at h
        · rename_i hw; subst hw
          have := iI d rest t h
          simp [nest, ifs]; omega
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h <;> simp at h
      · rename_i δ g rest
        have hn : nest (Tok.group δ g :: rest) = max (nest g + 1) (nest rest) := by simp [nest]
        have hi : ifs (Tok.group δ g :: rest) = ifs g + ifs rest := by simp [ifs]
        split at h
        · split at h
          · rename_i k hk; simp at h; subst h
            unfold nested at hk; split at hk
            · simp at hk
            · omega
          · rename_i d' hd
            obtain ⟨_, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              have := iE (d + 1) g t hk; omega
        · split at h
          · rename_i k hk; simp at h; subst h
            unfold nested at hk; split at hk
            · simp at hk
            · omega
          · rename_i d' hd
            obtain ⟨_, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              have := iE (d + 1) g t hk; omega
        · split at h
          · rename_i k hk; simp at h; subst h
            unfold nested at hk; split at hk
            · simp at hk
            · omega
          · rename_i d' hd
            obtain ⟨_, rfl⟩ := nested_ok hd
            split at h
            · simp at h
            · rename_i k hk; simp at h; subst h
              have := iB (d + 1) _ t hk
              rw [hn, hi] at this; omega
        · simp at h
      · simp at h
    · intro d ts t h
      simp only [conditional] at h
      split at h
      · rename_i k hk; simp at h; subst h
        unfold nested at hk; split at hk
        · simp at hk
        · omega
      · rename_i d' hd
        obtain ⟨_, rfl⟩ := nested_ok hd
        have := iCl (d + 1) [] (.ident wIf) ts t h; omega
    · intro d acc x ts t h
      simp only [clauses, List.tail_cons] at h
      split at h
      · rename_i k hk; simp at h; subst h; exact iE d ts t hk
      · rename_i c1 r1 hc1
        obtain ⟨c, rfl, _, -⟩ := sE d ts c1 r1 hc1
        have h2 := nest_append c r1; have h3 := ifs_append c r1
        split at h
        · rename_i k hk; simp at h; subst h
          have := iB d r1 t hk; omega
        · rename_i b r2 hb
          obtain ⟨y, rfl, _⟩ := sB d r1 b r2 hb
          have h4 := nest_append [y] r2; have h5 := ifs_append [y] r2
          simp only [List.singleton_append] at h4 h5
          split at h
          · rename_i w r3
            have h6 : nest (Tok.ident w :: r3) = nest r3 := by simp [nest]
            have h7 : ifs r3 ≤ ifs (Tok.ident w :: r3) := by simp [ifs]
            split at h
            · split at h
              · rename_i hif
                obtain ⟨r3', rfl⟩ := isWord_if hif
                have := iCl d _ (.ident wIf) r3' t h
                have h8 : nest (Tok.ident wIf :: r3') = nest r3' := by simp [nest]
                have h9 : ifs r3' ≤ ifs (Tok.ident wIf :: r3') := by simp [ifs]
                omega
              · split at h
                · simp at h
                · rename_i k hk; simp at h; subst h
                  have := iB d r3 t hk; omega
            · simp at h
          · simp at h

/-- T7. A depth refusal of the body needs `M + 1 ≤ nest ts + ifs ts`. No scan is
assumed. -/
theorem body_depth_needs (hL : ∀ g a, L g a = false → leadsN g a = false) {ts : List Tok}
    {t : Tok} (h : body L M ts = .error (.depth t)) : M + 1 ≤ nest ts + ifs ts := by
  unfold body bodyF at h
  split at h
  · simp at h
  · simp at h
  · rename_i k hk; simp at h; subst h
    simpa using (depthAt (M := M) hL _).1 0 ts t hk

/-- T7, under the scan: with at most `G ≤ M` nested groups and no `if`, there is no
depth refusal; group nesting alone never reaches `MAX_DEPTH`. -/
theorem body_no_depth_without_if (hL : ∀ g a, L g a = false → leadsN g a = false)
    {G : Nat} (hG : G ≤ M) {ts : List Tok} (hn : nest ts ≤ G) (hi : ifs ts = 0) (t : Tok) :
    body L M ts ≠ .error (.depth t) := by
  intro h; have := body_depth_needs hL h; omega

end VavFragment
