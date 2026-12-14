import Vav.Funs
import Vav.Semantics
import ResultModel

/-! Laws at the generated Rust lowerer. Parsing, printing, and source compilation remain premises. -/

namespace Vav

open Aeneas Aeneas.Std Result WP vav_core.core

def Structural (expression : Expression) (term : Term) : Prop :=
  (∀ arity, sourceScoped arity expression → targetScoped arity term) ∧
    targetNodes term ≤ 3 * sourceNodes expression

/-- Lowering preserves scope and expands a source node to at most three target nodes. -/
theorem lower_structure (expression : Expression) :
    lower expression ⦃ term => Structural expression term ⦄ := by
  induction expression with
  | Literal value => rw [lower]; simp [Structural, sourceScoped, targetScoped, sourceNodes, targetNodes]
  | Parameter index => rw [lower]; simp [Structural, sourceScoped, targetScoped, sourceNodes, targetNodes]
  | Not value ih =>
      obtain ⟨term, ht, hs, hn⟩ := spec_imp_exists ih
      rw [lower, ht]
      simp only [bind_tc_ok, spec_ok, Structural]
      constructor
      · intro arity inScope
        exact ⟨hs arity inScope, trivial, trivial⟩
      · simp only [sourceNodes, targetNodes]
        omega
  | And left right ihl ihr =>
      obtain ⟨l, hl, hsl, hnl⟩ := spec_imp_exists ihl
      obtain ⟨r, hr, hsr, hnr⟩ := spec_imp_exists ihr
      rw [lower, hl]
      simp only [bind_tc_ok, hr, spec_ok, Structural]
      constructor
      · intro arity inScope
        exact ⟨hsl arity inScope.1, hsr arity inScope.2, trivial⟩
      · simp only [sourceNodes, targetNodes]
        omega
  | Or left right ihl ihr =>
      obtain ⟨l, hl, hsl, hnl⟩ := spec_imp_exists ihl
      obtain ⟨r, hr, hsr, hnr⟩ := spec_imp_exists ihr
      rw [lower, hl]
      simp only [bind_tc_ok, hr, spec_ok, Structural]
      constructor
      · intro arity inScope
        exact ⟨hsl arity inScope.1, trivial, hsr arity inScope.2⟩
      · simp only [sourceNodes, targetNodes]
        omega
  | If condition yes no ihc ihy ihn =>
      obtain ⟨c, hc, hsc, hnc⟩ := spec_imp_exists ihc
      obtain ⟨y, hy, hsy, hny⟩ := spec_imp_exists ihy
      obtain ⟨n, hn, hsn, hnn⟩ := spec_imp_exists ihn
      rw [lower, hc]
      simp only [bind_tc_ok, hy, hn, spec_ok, Structural]
      constructor
      · intro arity inScope
        exact ⟨hsc arity inScope.1, hsy arity inScope.2.1, hsn arity inScope.2.2⟩
      · simp only [sourceNodes, targetNodes]
        omega

/-- Every environment observes the source's Boolean value after lowering. -/
theorem lower_meaning (expression : Expression) :
    lower expression ⦃ term => ∀ inputs, targetMeaning term inputs = sourceMeaning expression inputs ⦄ := by
  induction expression with
  | Literal value => rw [lower]; simp [targetMeaning, sourceMeaning]
  | Parameter index => rw [lower]; simp [targetMeaning, sourceMeaning]
  | Not value ih =>
      obtain ⟨term, ht, hm⟩ := spec_imp_exists ih
      rw [lower, ht]
      simp only [bind_tc_ok, spec_ok]
      intro inputs
      simp only [targetMeaning, sourceMeaning, hm]
      cases sourceMeaning value inputs <;> rfl
  | And left right ihl ihr =>
      obtain ⟨l, hl, hml⟩ := spec_imp_exists ihl
      obtain ⟨r, hr, hmr⟩ := spec_imp_exists ihr
      rw [lower, hl]
      simp only [bind_tc_ok, hr, spec_ok]
      intro inputs
      simp only [targetMeaning, sourceMeaning, hml, hmr]
      cases sourceMeaning left inputs <;> rfl
  | Or left right ihl ihr =>
      obtain ⟨l, hl, hml⟩ := spec_imp_exists ihl
      obtain ⟨r, hr, hmr⟩ := spec_imp_exists ihr
      rw [lower, hl]
      simp only [bind_tc_ok, hr, spec_ok]
      intro inputs
      simp only [targetMeaning, sourceMeaning, hml, hmr]
      cases sourceMeaning left inputs <;> rfl
  | If condition yes no ihc ihy ihn =>
      obtain ⟨c, hc, hmc⟩ := spec_imp_exists ihc
      obtain ⟨y, hy, hmy⟩ := spec_imp_exists ihy
      obtain ⟨n, hn, hmn⟩ := spec_imp_exists ihn
      rw [lower, hc]
      simp only [bind_tc_ok, hy, hn, spec_ok]
      intro inputs
      simp only [targetMeaning, sourceMeaning, hmc, hmy, hmn]

/-- The combined contract uses Minerva's shared executable-result rule. -/
theorem lower_spec (expression : Expression) :
    lower expression ⦃ term => Structural expression term ∧
      ∀ inputs, targetMeaning term inputs = sourceMeaning expression inputs ⦄ :=
  MinervaExtract.ResultModel.spec_and (lower_structure expression) (lower_meaning expression)

/-- The generated lowerer neither fails nor diverges, for every finite source tree. -/
theorem lower_total (expression : Expression) : ∃ term, lower expression = ok term := by
  obtain ⟨term, ht, _⟩ := spec_imp_exists (lower_spec expression)
  exact ⟨term, ht⟩

/-- The admitted arity premise is explicit; `usize` indices retain their exact values. -/
theorem lower_admitted (expression : Expression) (arity : Fin 9)
    (inScope : sourceScoped arity.val expression) :
    ∃ term, lower expression = ok term ∧ targetScoped arity.val term ∧
      targetNodes term ≤ 3 * sourceNodes expression ∧
      ∀ inputs, targetMeaning term inputs = sourceMeaning expression inputs := by
  obtain ⟨term, ht, ⟨hs, hn⟩, hm⟩ := spec_imp_exists (lower_spec expression)
  exact ⟨term, ht, hs arity.val inScope, hn, hm⟩

end Vav

/-- info: 'Vav.lower_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_structure

/-- info: 'Vav.lower_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_meaning

/-- info: 'Vav.lower_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_spec

/-- info: 'Vav.lower_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_total

/-- info: 'Vav.lower_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.lower_admitted
