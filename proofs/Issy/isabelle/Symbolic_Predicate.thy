theory Symbolic_Predicate imports Symbolic_Wire begin

datatype 'w postcondition = AfterEquals "'w Symbolic_Semantics.expression"
  | ReturnedEquals "'w Symbolic_Semantics.returned"
  | Both "'w postcondition" "'w postcondition"
  | Guard "'w Symbolic_Semantics.expression" "'w postcondition"
  | Alternative bool "'w postcondition"

fun eval_predicate :: "'w::linorder Symbolic_Semantics.scalar list \<Rightarrow>
    (('w Symbolic_Semantics.scalar + 'w Symbolic_Semantics.scalar) \<times> 'w Symbolic_Semantics.scalar)
    \<Rightarrow> 'w postcondition \<Rightarrow> bool option" where
  "eval_predicate inputs outcome (AfterEquals value) =
    map_option (\<lambda>expected. snd outcome = expected) (Symbolic_Semantics.eval_value inputs value)"
| "eval_predicate inputs outcome (ReturnedEquals value) =
    map_option (\<lambda>expected. fst outcome = expected) (Symbolic_Semantics.eval_returned inputs value)"
| "eval_predicate inputs outcome (Both left right) =
    (case (eval_predicate inputs outcome left, eval_predicate inputs outcome right) of
      (Some p, Some q) \<Rightarrow> Some (p \<and> q) | _ \<Rightarrow> None)"
| "eval_predicate inputs outcome (Guard condition claim) =
    (case (Symbolic_Semantics.eval_value inputs condition, eval_predicate inputs outcome claim) of
      (Some (Symbolic_Semantics.Boolean flag), Some p) \<Rightarrow> Some (flag \<longrightarrow> p)
    | _ \<Rightarrow> None)"
| "eval_predicate inputs outcome (Alternative flag claim) =
    map_option (\<lambda>p. isl (fst outcome) = flag \<longrightarrow> p) (eval_predicate inputs outcome claim)"

lemma mapped_success:
  fixes embed :: "'a \<Rightarrow> 'b"
  shows "inj embed \<Longrightarrow> map_sum embed embed returned = Inl (embed previous)
    \<longleftrightarrow> returned = Inl previous"
  by (cases returned) (auto simp: inj_def)

lemma mapped_refusal:
  fixes embed :: "'a \<Rightarrow> 'b"
  shows "inj embed \<Longrightarrow> map_sum embed embed returned = Inr (embed previous)
    \<longleftrightarrow> returned = Inr previous"
  by (cases returned) (auto simp: inj_def)

fun predicate_tree :: "('w \<Rightarrow> nat) \<Rightarrow> 'w postcondition \<Rightarrow> Symbolic_Wire.tree" where
  "predicate_tree word (AfterEquals value) = Symbolic_Wire.node 19 [Symbolic_Wire.value_tree word value]"
| "predicate_tree word (ReturnedEquals value) = Symbolic_Wire.node 20 [Symbolic_Wire.returned_tree word value]"
| "predicate_tree word (Both left right) = Symbolic_Wire.node 21 [predicate_tree word left, predicate_tree word right]"
| "predicate_tree word (Guard condition claim) =
    Symbolic_Wire.node 22 [Symbolic_Wire.value_tree word condition, predicate_tree word claim]"
| "predicate_tree word (Alternative flag claim) =
    Symbolic_Wire.node 24 [Symbolic_Wire.Atom (if flag then 1 else 0), predicate_tree word claim]"

fun widened_predicate :: "'w postcondition \<Rightarrow> bool" where
  "widened_predicate (AfterEquals value) = Symbolic_Wire.widened_value value"
| "widened_predicate (ReturnedEquals value) = Symbolic_Wire.widened_returned value"
| "widened_predicate (Both left right) = (widened_predicate left \<or> widened_predicate right)"
| "widened_predicate (Guard condition claim) =
    (Symbolic_Wire.widened_value condition \<or> widened_predicate claim)"
| "widened_predicate (Alternative _ claim) = widened_predicate claim"

definition predicate_contract_tree :: "('w \<Rightarrow> nat) \<Rightarrow> Symbolic_Wire.scalar_type list \<Rightarrow>
    Symbolic_Wire.scalar_type \<Rightarrow> 'w postcondition \<Rightarrow> Symbolic_Wire.tree" where
  "predicate_contract_tree word inputs payload claim = Symbolic_Wire.node 23
    [Symbolic_Wire.Atom (if widened_predicate claim then 2 else 1), Symbolic_Wire.list_tree (map Symbolic_Wire.sort_tree inputs),
     Symbolic_Wire.sort_tree payload, predicate_tree word claim]"

lemma predicate_tree_inj:
  "inj word \<Longrightarrow> predicate_tree word a = predicate_tree word b \<longleftrightarrow> a = b"
  by (induction a arbitrary: b; case_tac b)
    (auto simp: Symbolic_Wire.value_tree_inj Symbolic_Wire.returned_tree_inj)

lemma predicate_contract_tree_inj:
  assumes "inj word"
  shows "predicate_contract_tree word ia pa a = predicate_contract_tree word ib pb b
    \<longleftrightarrow> ia = ib \<and> pa = pb \<and> a = b"
proof -
  have si: "inj Symbolic_Wire.sort_tree" by (simp add: inj_def)
  show ?thesis by (auto simp: predicate_contract_tree_def si predicate_tree_inj[OF assms])
qed

lemma predicate_contract_encode_inj:
  assumes "inj word" "Symbolic_Wire.bounded (predicate_contract_tree word ia pa a)"
    "Symbolic_Wire.bounded (predicate_contract_tree word ib pb b)"
    "Symbolic_Wire.encode (predicate_contract_tree word ia pa a) =
      Symbolic_Wire.encode (predicate_contract_tree word ib pb b)"
  shows "ia = ib \<and> pa = pb \<and> a = b"
  using Symbolic_Wire.encode_injective[OF assms(2-4)] predicate_contract_tree_inj[OF assms(1)] by simp

hide_type (open) postcondition
hide_const (open) AfterEquals ReturnedEquals Both Guard Alternative eval_predicate predicate_tree
  widened_predicate predicate_contract_tree
end
