theory Symbolic_Words imports Symbolic_Semantics "HOL-Library.Word" begin

text \<open>A word comparison is fixed by its operands' wire atoms: the wire encodes a word by
  \<open>unat\<close>. Lean \<open>compare_wire\<close> proves the same equation for Aeneas \<open>U32\<close> and \<open>val\<close>.\<close>

lemma compare_wire:
  "Symbolic_Semantics.eval_comparison comparison (left :: 32 word) right =
    Symbolic_Semantics.eval_comparison comparison (unat left) (unat right)"
  by (cases comparison) (simp_all add: word_less_nat_alt word_le_nat_alt word_unat_eq_iff)

end
