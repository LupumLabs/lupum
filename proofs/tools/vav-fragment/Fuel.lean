import Theorems

/-!
# T1: the fuel never runs out

Measure: `8 * size ts + rank`, with the ranks of `Complete.lean`. Every call either
passes a stream of smaller `size` (a group's stream, or what follows a consumed
token) or the same stream to a function of lower rank; a successful `atom` or
`unary` consumes at least one token tree (from soundness).
-/

namespace VavFragment

variable {M : Nat}

theorem unwrap_size : ∀ (t : Tok) (g : List Tok), unwrap [t] = [.group .brace g] →
    size g + 1 ≤ size [t]
  | .group .brace g', g, h => by simp [unwrap] at h; subst h; simp [size]
  | .group .none [t'], g, h => by
    simp only [unwrap] at h; have := unwrap_size t' g h; simp [size] at this ⊢; omega
  | .group .none [], g, h => by simp [unwrap] at h
  | .group .none (_ :: _ :: _), g, h => by simp [unwrap] at h
  | .group .paren _, _, h | .group .bracket _, _, h => by simp [unwrap] at h
  | .ident _, _, h | .punct _ _, _, h | .lit _, _, h => by simp [unwrap] at h

theorem bangs_size (ts : List Tok) : size (bangs ts).2 ≤ size ts := by
  obtain ⟨ss, h, _⟩ := bangs_spec ts
  conv => rhs; rw [h]
  rw [size_append]; omega

theorem DAtom.size_pos {d c a} (h : DAtom M d c a) : 1 ≤ size c := by
  obtain ⟨t, c', rfl⟩ := h.ne_nil; rw [size_cons]; have := size_one_pos t; omega

theorem nested_err {M d : Nat} {t : Tok} {k : Err} (h : nested M d t = .error k) : k = .depth t := by
  unfold nested at h; split at h <;> simp at h; exact h.symm

section
variable {L : List Tok → Expr → Bool}

/-- No call runs out of fuel when given at least its measure. -/
def FuelAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ d ts, 8 * size ts + 1 ≤ n → block L M n d ts ≠ .error .fuel) ∧
  (∀ d ts, 8 * size ts + 6 ≤ n → tail L M n d ts ≠ .error .fuel) ∧
  (∀ d ts, 8 * size ts + 5 ≤ n → expression L M n d ts ≠ .error .fuel) ∧
  (∀ d dis con ts, 8 * size ts + 1 ≤ n → chains L M n d dis con ts ≠ .error .fuel) ∧
  (∀ d ts, 8 * size ts + 4 ≤ n → unary L M n d ts ≠ .error .fuel) ∧
  (∀ d ts, 8 * size ts + 3 ≤ n → atom L M n d ts ≠ .error .fuel) ∧
  (∀ d x ts, 8 * size (x :: ts) + 2 ≤ n → conditional L M n d (x :: ts) ≠ .error .fuel) ∧
  (∀ d acc x ts, 8 * size (x :: ts) + 1 ≤ n → clauses L M n d acc (x :: ts) ≠ .error .fuel)

/-- An error that is not a fuel error. -/
theorem err_ne {k : Err} {α β : Type} {x : Except Err α} (h : x ≠ .error .fuel) (e : x = .error k) :
    (Except.error k : Except Err β) ≠ .error .fuel := by
  subst e; intro h'; cases h'; exact h rfl

theorem fuelAt (hL : ∀ g a, L g a = false → leadsN g a = false) : ∀ n, FuelAt L M n := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    obtain ⟨sB, sT, sE, sC, sU, sA, sI, sCl⟩ := soundAt (M := M) hL n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d ts hn
      simp only [block]
      split
      · simp
      · rename_i g rest hh
        obtain ⟨t, rfl, hu⟩ := hidden_brace hh
        have h1 := unwrap_size t g hu
        have h2 := size_cons t rest
        have := iT d g (by omega)
        split
        · simp
        · simp
        · rename_i k hk; exact err_ne this hk
    · intro d ts hn
      rw [tail.eq_def]; dsimp only
      split
      · rename_i w tl
        split
        · exact iI d _ _ (by omega)
        · exact iE d _ (by omega)
      · exact iA d _ (by omega)
      · rename_i g tl
        split
        · rename_i a rest ha
          obtain ⟨c, hc, hd⟩ := sA d _ a rest ha
          have := hd.size_pos
          have hs : size (Tok.group .none g :: tl) = size c + size rest := by rw [hc, size_append]
          split
          · simp
          · exact iC d [] [a] rest (by omega)
        · rename_i k hk; exact err_ne (iA d _ (by omega)) hk
      · exact iE d _ (by omega)
    · intro d ts hn
      simp only [expression]
      split
      · rename_i u rest hu
        obtain ⟨c, hc, hd⟩ := sU d ts u rest hu
        have := DUnary.ne_nil hd
        have hs : size ts = size c + size rest := by rw [hc, size_append]
        exact iC d [] [u] rest (by omega)
      · rename_i k hk; exact err_ne (iU d ts (by omega)) hk
    · intro d dis con ts hn
      rw [chains.eq_def]; dsimp only
      split
      · rename_i s rest
        have hs : size (Tok.punct .amp true :: Tok.punct .amp s :: rest) = size rest + 2 := by
          simp only [size] <;> omega
        split
        · rename_i u rest' hu
          obtain ⟨c, hc, hd⟩ := sU d rest u rest' hu
          have := DUnary.ne_nil hd
          have hs' : size rest = size c + size rest' := by rw [hc, size_append]
          exact iC d dis (con ++ [u]) rest' (by omega)
        · rename_i k hk; exact err_ne (iU d rest (by omega)) hk
      · rename_i s rest
        have hs : size (Tok.punct .pipe true :: Tok.punct .pipe s :: rest) = size rest + 2 := by
          simp only [size] <;> omega
        split
        · rename_i u rest' hu
          obtain ⟨c, hc, hd⟩ := sU d rest u rest' hu
          have := DUnary.ne_nil hd
          have hs' : size rest = size c + size rest' := by rw [hc, size_append]
          exact iC d _ [u] rest' (by omega)
        · rename_i k hk; exact err_ne (iU d rest (by omega)) hk
      · simp
    · intro d ts hn
      simp only [unary]
      have := bangs_size ts
      split
      · simp
      · rename_i k hk; exact err_ne (iA d _ (by omega)) hk
    · intro d ts hn
      rw [atom.eq_def]; dsimp only
      split
      · rename_i w rest
        split
        · exact iI d _ _ (by omega)
        · split
          · simp
          · split
            · simp
            · split <;> simp
      · rename_i δ g rest
        have hs : size (Tok.group δ g :: rest) = size g + 1 + size rest := by simp [size]
        split
        · split
          · rename_i _ k hk; simp [nested_err hk]
          · rename_i d' hn'
            have := iE d' g (by omega)
            split
            · simp
            · simp
            · rename_i k hk; exact err_ne this hk
        · split
          · rename_i _ k hk; simp [nested_err hk]
          · rename_i d' hn'
            have := iE d' g (by omega)
            split
            · simp
            · simp
            · rename_i k hk; exact err_ne this hk
        · split
          · rename_i _ k hk; simp [nested_err hk]
          · rename_i d' hn'
            have := iB d' (Tok.group .brace g :: rest) (by omega)
            split
            · simp
            · rename_i k hk; exact err_ne this hk
        · simp
      · simp
    · intro d x ts hn
      simp only [conditional]
      split
      · rename_i _ k hk; simp [nested_err hk]
      · exact iCl _ [] x ts (by omega)
    · intro d acc x ts hn
      simp only [clauses, List.tail_cons]
      have hx := size_cons x ts
      have hx1 := size_one_pos x
      split
      · rename_i k hk; exact err_ne (iE d ts (by omega)) hk
      · rename_i c1 r1 hc1
        obtain ⟨c, hc, hd, -⟩ := sE d ts c1 r1 hc1
        have hcs := hd.size_pos
        have hs1 : size ts = size c + size r1 := by rw [hc, size_append]
        split
        · rename_i k hk; exact err_ne (iB d r1 (by omega)) hk
        · rename_i b r2 hb
          obtain ⟨t, rfl, _⟩ := sB d r1 b r2 hb
          have hs2 := size_cons t r2
          have ht1 := size_one_pos t
          split
          · rename_i w r3
            have hs3 : size (Tok.ident w :: r3) = size r3 + 1 := by simp [size]
            split
            · split
              · rename_i hif
                obtain ⟨r3', rfl⟩ := isWord_if hif
                exact iCl d _ _ r3' (by omega)
              · split
                · simp
                · rename_i k hk; exact err_ne (iB d r3 (by omega)) hk
            · simp
          · simp

end

/-- T1. The parser is total and its fuel `8 * size ts + 8` never runs out, for any
stream and either reading of `leads`. -/
theorem body_total {L : List Tok → Expr → Bool} (hL : ∀ g a, L g a = false → leadsN g a = false)
    (ts : List Tok) : body L M ts ≠ .error .fuel := by
  have := (fuelAt (M := M) hL (fuel ts)).1 0 ts (by simp [fuel])
  unfold body bodyF
  split
  · simp
  · simp
  · rename_i k hk; exact err_ne this hk

end VavFragment
