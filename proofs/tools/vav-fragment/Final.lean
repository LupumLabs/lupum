import Prefix
import Steps

/-!
# The headline theorems at `MAX_DEPTH = 32`, with their axioms

Every theorem above keeps the bound `M` as a parameter; here `M = 32`. `leadsN` is
`Expr::leads` as the Rust now reads it (invisible groups only); every statement
except completeness and T5 also holds for any `L` refusing at least as much
(`leadsAll`, the earlier reading, included).
-/

namespace VavFragment

/-- T1. Total, and the fuel `8 * size ts + 8` never runs out. -/
theorem T1 (ts : List Tok) : body leadsN 32 ts ≠ .error .fuel := body_total leadsN_ge ts

/-- T2. At most `7 * 32 = 224` native frames of the seven recursive functions, for
every stream, accepted or refused. -/
theorem T2 (n : Nat) (ts : List Tok) : (bodyI leadsN 32 n ts).peak ≤ 224 :=
  body_frames (by decide) n ts

/-- T2, flat streams: at most 6 frames, whatever the length. -/
theorem T2_flat (n : Nat) (g : List Tok) (hg : flat g = true) :
    (bodyI leadsN 32 n [.group .brace g]).peak ≤ 6 := body_frames_flat leadsN_ge n g hg

/-- The instrumented parser is the parser. -/
theorem T2_same (ts : List Tok) :
    (bodyI leadsN 32 (fuel ts) ts).res = match body leadsN 32 ts with
      | .ok e => .ok (e, [])
      | .error k => .error k := bodyI_res _ _

/-- T3. Every returned tree has height at most `4 * 32 = 128` `Expr` nodes. -/
theorem T3 {ts : List Tok} {e : Expr} (h : body leadsN 32 ts = .ok e) : height e ≤ 128 :=
  body_height leadsN_ge (by decide) h

/-- T4, soundness. -/
theorem T4_sound {ts : List Tok} {e : Expr} (h : body leadsN 32 ts = .ok e) : DBody 32 ts e :=
  body_sound leadsN_ge h

/-- T4, completeness. -/
theorem T4_complete {ts : List Tok} {e : Expr} (h : DBody 32 ts e) : body leadsN 32 ts = .ok e :=
  body_complete h

/-- T4, uniqueness, at any bounds. -/
theorem T4_unique {M M' : Nat} {ts : List Tok} {e e' : Expr} (h : DBody M ts e)
    (h' : DBody M' ts e') : e = e' := body_unique h h'

/-- T4 for the earlier Rust reading (`leadsAll`): sound, not complete. -/
theorem T4_leadsAll_sound {ts : List Tok} {e : Expr} (h : body leadsAll 32 ts = .ok e) :
    DBody 32 ts e := body_sound leadsAll_ge h
theorem T4_leadsAll_incomplete : DBody 32 cex cexTree ∧ body leadsAll 32 cex = .error .unsupported :=
  ⟨cex_derivable.mono (by decide), cex_rust_reading_32⟩

/-- T5. A depth refusal at `t` is exactly a derivation prefix needing level 32 at `t`. -/
theorem T5 {ts : List Tok} {t : Tok} : body leadsN 32 ts = .error (.depth t) ↔ PBody 32 ts t :=
  body_depth_iff

/-- T6. At most `8 * size ts + 2` steps of the model's counter (calls and loop
iterations of the seven functions, and iterations of the `!`, `unwrap` and `leads`
loops, `leads` in both `tail` and `block`), for any fuel. -/
theorem T6 (n : Nat) (ts : List Tok) : (bodyI leadsN 32 n ts).steps ≤ 8 * size ts + 2 :=
  body_steps n ts

/-- T7. A depth refusal needs `33 ≤ nest + ifs`; with at most 32 nested groups (the
scan's limit) and no `if`, there is none. -/
theorem T7 {ts : List Tok} {t : Tok} (h : body leadsN 32 ts = .error (.depth t)) :
    33 ≤ nest ts + ifs ts := body_depth_needs leadsN_ge h
theorem T7_scan {ts : List Tok} (hn : nest ts ≤ 32) (hi : ifs ts = 0) (t : Tok) :
    body leadsN 32 ts ≠ .error (.depth t) := body_no_depth_without_if leadsN_ge (G := 32) (Nat.le_refl _) hn hi t

end VavFragment

#print axioms VavFragment.T1
#print axioms VavFragment.T2
#print axioms VavFragment.T2_flat
#print axioms VavFragment.T2_same
#print axioms VavFragment.T3
#print axioms VavFragment.T4_sound
#print axioms VavFragment.T4_complete
#print axioms VavFragment.T4_unique
#print axioms VavFragment.T4_leadsAll_sound
#print axioms VavFragment.T4_leadsAll_incomplete
#print axioms VavFragment.T5
#print axioms VavFragment.T6
#print axioms VavFragment.T7
#print axioms VavFragment.T7_scan
#print axioms VavFragment.body_total
#print axioms VavFragment.body_frames
#print axioms VavFragment.body_height
#print axioms VavFragment.body_depth_iff
#print axioms VavFragment.body_depth_needs
